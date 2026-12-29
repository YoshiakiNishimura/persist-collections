#include <array>
// Linux adapters for the same trace as examples/five.rs.
#include <rocksdb/db.h>
#include <lmdb.h>
#include <endian.h>
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>
using U = uint64_t;
using Clock = std::chrono::steady_clock;
using namespace std;
static void check(int rc) { if(rc) throw runtime_error(mdb_strerror(rc)); }
static void check(const rocksdb::Status& s) { if(!s.ok()) throw runtime_error(s.ToString()); }
static void require(bool ok) { if(!ok) throw runtime_error("mismatched record"); }
static U decode(const void* data,size_t size){
    require(size==8);
    U x;
    memcpy(&x,data,8);
    return be64toh(x);
}
template<class F> void run_ranges(F scan){
    vector<pair<U,U>> rows;
    rows.reserve(1000);
    vector<U> times;
    U total=0;
    for(U i=0;i<200;i++){
        U lo=((i%100*7919+17)%100000)%99001;
        rows.clear();
        auto start=Clock::now();
        scan(lo,lo+999,rows);
        U ns=chrono::duration_cast<chrono::nanoseconds>(Clock::now()-start).count();
        require(rows.size()==1000);
        for(U j=0;j<1000;j++)require(rows[j]==make_pair(lo+j,(lo+j)*31+7));
        if(i>=100){times.push_back(ns);total+=ns;}
    }
    sort(times.begin(),times.end());
    cout<<total<<","<<times[49]<<","<<times[98]<<endl;
}
struct Lmdb {
    void scan(){
        MDB_txn* tx;
        MDB_dbi db;
        MDB_cursor* c;
        check(mdb_txn_begin(env,nullptr,MDB_RDONLY,&tx));
        check(mdb_dbi_open(tx,nullptr,0,&db));
        check(mdb_cursor_open(tx,db,&c));
        run_ranges([&](U lo,U hi,auto& rows){
            U a=htobe64(lo);
            MDB_val k{8,&a},v{};
            int rc=mdb_cursor_get(c,&k,&v,MDB_SET_RANGE);
            while(!rc){
                U key=decode(k.mv_data,k.mv_size);
                if(key>hi)break;
                rows.emplace_back(key,decode(v.mv_data,v.mv_size));
                rc=mdb_cursor_get(c,&k,&v,MDB_NEXT);
            }
            if(rc!=MDB_NOTFOUND)check(rc);
        });
        mdb_cursor_close(c);
        mdb_txn_abort(tx);
    }
    MDB_env* env{};
    explicit Lmdb(const char* path) {
        check(mdb_env_create(&env));
        check(mdb_env_set_mapsize(env, 512ULL<<20));
        check(mdb_env_open(env,path,0,0600));
    }
    ~Lmdb(){mdb_env_close(env);}
    template<class F> void transaction(bool write,F body) {
        MDB_txn* tx;
        check(mdb_txn_begin(env,nullptr,write?0:MDB_RDONLY,&tx));
        MDB_dbi db;
        check(mdb_dbi_open(tx,nullptr,0,&db));
        body([&](U k,U v) {
            U a=htobe64(k),b=htobe64(v);
            MDB_val key{8,&a}, val{8,&b};
            if(write) check(mdb_put(tx,db,&key,&val,0));
            else { check(mdb_get(tx,db,&key,&val));require(val.mv_size==8 && !memcmp(val.mv_data,&b,8)); }
        });
        if(write) check(mdb_txn_commit(tx)); else mdb_txn_abort(tx);
    }
};
struct Rocks {
    void scan(){
        unique_ptr<rocksdb::Iterator> it(db->NewIterator(rocksdb::ReadOptions{}));
        run_ranges([&](U lo,U hi,auto& rows){
            U a=htobe64(lo);
            for(it->Seek(rocksdb::Slice((char*)&a,8));it->Valid();it->Next()){
                auto k=it->key();
                U key=decode(k.data(),k.size());
                if(key>hi)break;
                auto v=it->value();
                rows.emplace_back(key,decode(v.data(),v.size()));
            }
            check(it->status());
        });
    }
    unique_ptr<rocksdb::DB> db;
    explicit Rocks(const char* path) {
        rocksdb::Options opts;
        opts.create_if_missing=true;
        opts.compression=rocksdb::kNoCompression;
        rocksdb::DB* raw=nullptr;
        check(rocksdb::DB::Open(opts,path,&raw));
        db.reset(raw);
    }
    template<class F> void transaction(bool write,F body) {
        rocksdb::WriteBatch batch;
        rocksdb::ReadOptions ro;
        if(!write) ro.snapshot=db->GetSnapshot();
        body([&](U k,U v) {
            U a=htobe64(k),b=htobe64(v);
            rocksdb::Slice key((char*)&a,8), val((char*)&b,8);
            if(write) check(batch.Put(key,val));
            else { string got;check(db->Get(ro,key,&got));require(val==got); }
        });
        if(write) {
            rocksdb::WriteOptions wo;
            wo.sync=true;
            check(db->Write(wo,&batch));
        } else db->ReleaseSnapshot(ro.snapshot);
    }
};
template<class DB> void run(const char* path,U width,U stride,U offset) {
    auto db=make_unique<DB>(path);
    auto key=[](U i){return (i*7919+17)%100000;};
    auto elapsed=[](auto t){return chrono::duration_cast<chrono::nanoseconds>(Clock::now()-t).count();};
    auto t=Clock::now();
    db->transaction(true,[&](auto op){for(U k=0;k<100000;k++) op(stride*k,k*31+7);});
    if(!width)return db->scan();
    auto load=elapsed(t);
    t=Clock::now();
    db->transaction(false,[&](auto op){for(U i=0;i<10000;i++) op(stride*key(i),key(i)*31+7);});
    auto read=elapsed(t);
    vector<U> times;
    U total=0;
    if(width==9){
        times.reserve(1024);
        U views=0,reads=0;
        auto start=Clock::now();
        for(U i=0;i<1024;i++){
            U k=key(i);
            t=Clock::now();
            db->transaction(true,[&](auto op){op(k,k*31+8);});
            auto ns=elapsed(t);
            times.push_back(ns);
            total+=ns;
            t=Clock::now();
            db->transaction(false,[&](auto op){
                auto r=Clock::now();
                for(U j=0;j<9;j++){
                    U n=(i+j*12347)%100000;
                    op(key(n),key(n)*31+7+(n<=i));
                }
                reads+=elapsed(r);
            });
            views+=elapsed(t);
        }
        auto wall=elapsed(start);
        db.reset();
        db=make_unique<DB>(path);
        db->transaction(false,[&](auto op){
            for(U i=0;i<100000;i++)op(key(i),key(i)*31+7+(i<1024));
        });
        sort(times.begin(),times.end());
        cout<<wall<<","<<views-reads<<","<<reads<<","<<total<<","<<times[511]<<","<<times[1013]<<endl;
        return;
    }
    const bool detail=getenv("PC_INSERT_DETAIL") && offset;
    U count=detail && getenv("PC_INSERT_COUNT") ? stoull(getenv("PC_INSERT_COUNT")) : 1024;
    require(count && count<=1024 && count%width==0);
    const U ratio=getenv("PC_GROUP_READS") ? stoull(getenv("PC_GROUP_READS")) : 0;
    require(!ratio || (detail && width==128 && (ratio==1 || ratio==9)));
    vector<U> lookups;
    lookups.reserve(count/width);
    times.reserve(count/width);
    cerr<<"BEGIN-UPDATES\n";
    auto begin=Clock::now();
    for(U start=0;start<count;start+=width){
        t=Clock::now();
        db->transaction(true,[&](auto op){
            for(U i=start;i<start+width;i++)op(stride*key(i)+offset,key(i)*31+8);
        });
        auto ns=elapsed(t);
        times.push_back(ns);total+=ns;
        if(ratio){
            t=Clock::now();
            db->transaction(false,[&](auto op){
                for(U i=start;i<start+width;i++){
                    op(2*key(i)+1,key(i)*31+8);
                    for(U j=1;j<ratio;j++){
                        U k=key(i+j*12347);
                        op(2*k,k*31+7);
                    }
                }
            });
            lookups.push_back(elapsed(t));
        }
    }
    auto wall=elapsed(begin);
    cerr<<"END-UPDATES\n";
    db.reset();
    t=Clock::now();
    db=make_unique<DB>(path);
    auto reopen=elapsed(t);
    db->transaction(false,[&](auto op){
        for(U i=0;i<100000;i++)op(stride*key(i),key(i)*31+7+(!offset && i<1024));
        for(U i=0;i<count*offset;i++)op(stride*key(i)+1,key(i)*31+8);
    });
    if(detail){
        cout<<wall<<",0,"<<reopen<<"\n";
        for(auto ns:times)cout<<ns<<"\n";
        for(auto ns:lookups)cout<<ns<<"\n";
        return;
    }
    sort(times.begin(),times.end());
    cout<<load<<","<<read<<","<<total<<","<<times[(times.size()-1)/2]<<","<<times[(times.size()*99-1)/100]<<"\n";
}
#include "pinned_mix.hpp"
#include "point_mix.hpp"
int main(int argc,char** argv){
    require(argc==4||argc==5);
    U w=stoull(argv[3]);
    if(argc==5 && string(argv[4])=="points"){
        if(string(argv[1])=="lmdb")pinned::points<pinned::LM>(argv[2],w);
        else {require(string(argv[1])=="rocksdb");pinned::points<pinned::RD>(argv[2],w);}
        return 0;
    }
    if(argc==5 && string(argv[4])=="pinned"){
        if(string(argv[1])=="lmdb")pinned::run<pinned::LM>(argv[2],w);
        else {require(string(argv[1])=="rocksdb");pinned::run<pinned::RD>(argv[2],w);}
        return 0;
    }
    require(w==9||w==0||w==1||w==128);
    string mode=argc==5?argv[4]:"";
    require(argc==4 || ((w==1 || w==128) && mode=="insert") || (w==1 && mode=="overwrite"));
    U stride=argc==5?2:1, offset=mode=="insert";
    if(string(argv[1])=="lmdb")run<Lmdb>(argv[2],w,stride,offset);
    else {require(string(argv[1])=="rocksdb");run<Rocks>(argv[2],w,stride,offset);}
}
