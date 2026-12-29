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
static U clients=4;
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
        if(create) for(U i=0;i<clients;i++)put(tx,i,0);
        check(mdb_txn_commit(tx));
    }
    MDB_txn* snapshot{};
    void pin(){check(mdb_txn_begin(env,nullptr,MDB_RDONLY,&snapshot));}
    void verify_pin(){
        for(U k=0;k<clients;k++)require(read(snapshot,k)==0);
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
    bool inc(U k) {
        MDB_txn* tx;
        check(mdb_txn_begin(env,nullptr,0,&tx));
        put(tx,k,read(tx,k)+1);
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
        for(U k=0;k<clients;k++){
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
            for(U k=0;k<clients;k++)check(batch.Put(encode(k),encode(0)));
            check(db->Write(wo,&batch));
        }
    }
    U get(U k) {
        string v;
        check(db->Get(rocksdb::ReadOptions{},encode(k),&v));
        return decode(v.data(),v.size());
    }
    bool inc(U k) {
        unique_lock lock(guard,defer_lock);
        if constexpr(serial)lock.lock();
        unique_ptr<rocksdb::Transaction> tx(db->BeginTransaction(wo));
        string v;
        auto key=encode(k);
        check(tx->GetForUpdate(rocksdb::ReadOptions{},key,&v));
        check(tx->Put(key,encode(decode(v.data(),v.size())+1)));
        auto status=tx->Commit();
        if(status.IsBusy()||status.IsTryAgain())return false;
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
            while(!db->inc(hot?0:id)){
                require(++n<1024);
                seed=seed*6364136223846793005ULL+1;
                U cap=100ULL<<min<U>(n-1,6);
                this_thread::sleep_for(chrono::microseconds((seed>>32)%(cap+1)));
            }
            times[id].push_back(chrono::duration_cast<chrono::nanoseconds>(Clock::now()-start).count());
            retries[id]+=n;
        }
        ends[id]=Clock::now();
    });
    auto start=Clock::now();
    gate.arrive_and_wait();
    for(auto& job:jobs)job.join();
    auto elapsed=chrono::duration_cast<chrono::nanoseconds>(*max_element(ends.begin(),ends.end())-start).count();
    if(pinned){db->verify_pin(); db->unpin();}
    db.reset();
    db=make_unique<DB>(path,false);
    vector<U> all;
    U count=0;
    for(U k=0;k<clients;k++){
        require(db->get(k)==(hot?(k==0?256:0):256/clients));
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
    if(engine=="lmdb")run<Lmdb>(argv[2],hot);
    else if(engine=="rocksdb")run<Rocks<false>>(argv[2],hot);
    else {require(engine=="mutex");run<Rocks<true>>(argv[2],hot);}
}
