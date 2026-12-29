// Same 256-operation read-modify-write trace as examples/contend.rs.
#include <rocksdb/utilities/optimistic_transaction_db.h>
#include <rocksdb/utilities/transaction.h>
#include <lmdb.h>
#include <cstdlib>
#include <endian.h>
#include <algorithm>
#include <array>
#include <barrier>
#include <chrono>
#include <cstring>
#include <iostream>
#include <memory>
#include <mutex>
#include <thread>
#include <vector>
using namespace std;
using U = uint64_t;
static U clients=4, domain, stride, range_width;
static bool intervals, common, streaming;
static U first(U k){return common?0:k;}
static U width(){return intervals?range_width:1;}
using Clock = chrono::steady_clock;
static void check(int code) { if(code) throw runtime_error(mdb_strerror(code)); }
static void check(const rocksdb::Status& s) { if(!s.ok()) throw runtime_error(s.ToString()); }
static void require(bool ok) { if(!ok) throw runtime_error("invalid counter or retry limit"); }
static U decode(const void* data,size_t n) {
    require(n==8);
    U x;
    memcpy(&x,data,8);
    return be64toh(x);
}
struct Lmdb {
    MDB_env* env{};
    MDB_dbi db{};
    Lmdb(const char* path,bool create) {
        check(mdb_env_create(&env));
        check(mdb_env_set_mapsize(env,512ULL<<20));
        check(mdb_env_open(env,path,0,0600));
        MDB_txn* tx;
        check(mdb_txn_begin(env,nullptr,0,&tx));
        check(mdb_dbi_open(tx,nullptr,0,&db));
        if(create) for(U i=0;i<domain;i++)put(tx,i,0);
        check(mdb_txn_commit(tx));
    }
    MDB_txn* snapshot{};
    void pin(){check(mdb_txn_begin(env,nullptr,MDB_RDONLY,&snapshot));}
    void verify_pin(){
        for(U k=0;k<domain;k++)require(read(snapshot,k)==0);
    }
    void unpin(){mdb_txn_abort(snapshot);}
    ~Lmdb(){mdb_env_close(env);}
    void put(MDB_txn* tx,U k,U v) {
        U a=htobe64(k),b=htobe64(v);
        MDB_val key{8,&a},val{8,&b};
        check(mdb_put(tx,db,&key,&val,0));
    }
    U read(MDB_txn* tx,U k) {
        U a=htobe64(k);
        MDB_val key{8,&a},val{};
        check(mdb_get(tx,db,&key,&val));
        return decode(val.mv_data,val.mv_size);
    }
    bool inc(U k,U& sum) {
        MDB_txn* tx;
        check(mdb_txn_begin(env,nullptr,0,&tx));
        sum=0;
        U value=0;
        if(intervals && streaming){
            MDB_cursor* cursor{};
            check(mdb_cursor_open(tx,db,&cursor));
            U start=first(k), raw=htobe64(start);
            MDB_val key{8,&raw}, val{};
            bool found=false;
            for(U offset=0;offset<width();offset++){
                check(mdb_cursor_get(cursor,&key,&val,offset?MDB_NEXT:MDB_SET_RANGE));
                U i=decode(key.mv_data,key.mv_size);
                require(i==start+offset);
                U v=decode(val.mv_data,val.mv_size);
                sum+=v;
                if(i==k){value=v;found=true;}
            }
            require(found);
            mdb_cursor_close(cursor);
        } else for(U i=first(k);i<first(k)+width();i++){
            U v=read(tx,i);
            sum+=v;
            if(i==k)value=v;
        }
        put(tx,k,value+1);
        check(mdb_txn_commit(tx));
        return true;
    }
    U get(U k) {
        MDB_txn* tx;
        check(mdb_txn_begin(env,nullptr,MDB_RDONLY,&tx));
        auto v=read(tx,k);
        mdb_txn_abort(tx);
        return v;
    }
};
static string encode(U n) {
    U v=htobe64(n);
    return string(reinterpret_cast<char*>(&v),8);
}
template<bool serial> struct Rocks {
    unique_ptr<rocksdb::OptimisticTransactionDB> db;
    rocksdb::WriteOptions wo;
    const rocksdb::Snapshot* snapshot{};
    void pin(){snapshot=db->GetSnapshot(); require(snapshot!=nullptr);}
    void verify_pin(){
        rocksdb::ReadOptions ro;
        ro.snapshot=snapshot;
        for(U k=0;k<domain;k++){
            string v;
            check(db->Get(ro,encode(k),&v));
            require(decode(v.data(),v.size())==0);
        }
    }
    void unpin(){db->ReleaseSnapshot(snapshot);}
    mutex guard;
    Rocks(const char* path,bool create) {
        rocksdb::Options opts;
        opts.create_if_missing=create;
        opts.compression=rocksdb::kNoCompression;
        rocksdb::OptimisticTransactionDB* raw=nullptr;
        check(rocksdb::OptimisticTransactionDB::Open(opts,path,&raw));
        db.reset(raw);
        wo.sync=true;
        if(create) {
            rocksdb::WriteBatch batch;
            for(U k=0;k<domain;k++)check(batch.Put(encode(k),encode(0)));
            check(db->Write(wo,&batch));
        }
    }
    U get(U k) {
        string v;
        check(db->Get(rocksdb::ReadOptions{},encode(k),&v));
        return decode(v.data(),v.size());
    }
    bool inc(U k,U& sum) {
        unique_lock lock(guard,defer_lock);
        if constexpr(serial)lock.lock();
        unique_ptr<rocksdb::Transaction> tx(db->BeginTransaction(wo));
        rocksdb::ReadOptions ro;
        if(intervals){
            tx->SetSnapshot();
            ro.snapshot=tx->GetSnapshot();
            require(ro.snapshot!=nullptr);
        }
        U value=0;
        sum=0;
        for(U i=first(k);i<first(k)+width();i++){
            string v;
            auto s=tx->GetForUpdate(ro,encode(i),&v);
            if(s.IsBusy())return false;
            check(s);
            auto x=decode(v.data(),v.size());
            sum+=x;
            if(i==k)value=x;
        }
        check(tx->Put(encode(k),encode(value+1)));
        auto status=tx->Commit();
        if(status.IsBusy()||(!intervals && status.IsTryAgain()))return false;
        check(status);
        return true;
    }
};
template<class DB> void run(const char* path,bool hot) {
    auto db=make_unique<DB>(path,true);
    bool pinned=getenv("PC_PIN")!=nullptr;
    if(pinned){db->pin(); db->verify_pin();}
    barrier gate(clients+1);
    vector<vector<U>> times(clients);
    vector<vector<U>> sums(clients);
    vector<U> retries(clients);
    vector<Clock::time_point> ends(clients);
    vector<thread> jobs;
    for(U id=0;id<clients;id++)jobs.emplace_back([&,id]{
        U seed=17+id;
        times[id].reserve(256/clients);
        gate.arrive_and_wait();
        for(U j=0;j<256/clients;j++){
            auto start=Clock::now();
            U n=0;
            U sum=0;
            while(!db->inc(hot?0:id*stride,sum)){
                require(++n<1024);
                seed=seed*6364136223846793005ULL+1;
                U cap=100ULL<<min<U>(n-1,6);
                this_thread::sleep_for(chrono::microseconds((seed>>32)%(cap+1)));
            }
            if(intervals)sums[id].push_back(sum);
            times[id].push_back(chrono::duration_cast<chrono::nanoseconds>(Clock::now()-start).count());
            retries[id]+=n;
        }
        ends[id]=Clock::now();
    });
    bool audit=getenv("PC_AUDIT")!=nullptr;
    if(audit)cerr<<"PC_BEGIN\n";
    auto start=Clock::now();
    gate.arrive_and_wait();
    for(auto& job:jobs)job.join();
    if(audit)cerr<<"PC_END\n";
    auto elapsed=chrono::duration_cast<chrono::nanoseconds>(*max_element(ends.begin(),ends.end())-start).count();
    if(pinned){db->verify_pin(); db->unpin();}
    db.reset();
    db=make_unique<DB>(path,false);
    vector<U> all;
    if(intervals){
        vector<U> combined;
        for(auto& seq:sums){
            require(seq.size()==256/clients);
            if(common)combined.insert(combined.end(),seq.begin(),seq.end());
            else for(U i=0;i<seq.size();i++)require(seq[i]==i);
        }
        sort(combined.begin(),combined.end());
        for(U i=0;i<combined.size();i++)require(combined[i]==i);
    }
    for(U k=0;k<domain;k++){
        U expected=hot?(k==0?256:0):(k%stride==0 && k/stride<clients?256/clients:0);
        require(db->get(k)==expected);
    }
    U count=0;
    for(U k=0;k<clients;k++){

        all.insert(all.end(),times[k].begin(),times[k].end());
        count+=retries[k];
    }
    sort(all.begin(),all.end());
    cout<<elapsed<<","<<count<<","<<all[127]<<","<<all[253]<<","<<all[255]<<endl;
}
int main(int argc,char** argv){
    require(argc==4 || argc==5);
    if(argc==5) clients=stoul(argv[4]);
    require(clients==1 || clients==4 || clients==8);
    string engine=argv[1];
    bool hot=string(argv[3])=="hot";
    streaming=getenv("PC_STREAM")!=nullptr;
    common=string(argv[3])=="shared";
    intervals=common||string(argv[3])=="partition";
    const char* w=getenv("PC_RANGE_WIDTH");
    range_width=w?stoull(w):clients;
    require(range_width>=clients && range_width<=UINT64_MAX/clients);
    domain=intervals?clients*range_width:clients;
    stride=intervals&&!common?range_width:1;
    if(engine=="lmdb")run<Lmdb>(argv[2],hot);
    else if(engine=="rocksdb")run<Rocks<false>>(argv[2],hot);
    else {require(engine=="mutex");run<Rocks<true>>(argv[2],hot);}
}
