// Linux adapters for the same trace as examples/five.rs.
#include <rocksdb/db.h>
#include <lmdb.h>
#include <endian.h>
#include <algorithm>
#include <chrono>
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
struct Lmdb {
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
template<class DB> void run(const char* path,U width) {
    auto db=make_unique<DB>(path);
    auto key=[](U i){return (i*7919+17)%100000;};
    auto elapsed=[](auto t){return chrono::duration_cast<chrono::nanoseconds>(Clock::now()-t).count();};
    auto t=Clock::now();
    db->transaction(true,[](auto op){for(U k=0;k<100000;k++) op(k,k*31+7);});
    auto load=elapsed(t);
    t=Clock::now();
    db->transaction(false,[&](auto op){for(U i=0;i<10000;i++) op(key(i),key(i)*31+7);});
    auto read=elapsed(t);
    vector<U> times;
    U total=0;
    cerr<<"BEGIN-UPDATES\n";
    for(U start=0;start<1024;start+=width){
        t=Clock::now();
        db->transaction(true,[&](auto op){
            for(U i=start;i<start+width;i++)op(key(i),key(i)*31+8);
        });
        auto ns=elapsed(t);
        times.push_back(ns);total+=ns;
    }
    cerr<<"END-UPDATES\n";
    db.reset();
    db=make_unique<DB>(path);
    db->transaction(false,[&](auto op){
        for(U i=0;i<100000;i++)op(key(i),key(i)*31+7+(i<1024));
    });
    sort(times.begin(),times.end());
    cout<<load<<","<<read<<","<<total<<","<<times[(times.size()-1)/2]<<","<<times[(times.size()*99-1)/100]<<"\n";
}
int main(int argc,char** argv){
    require(argc==4);
    U w=stoull(argv[3]);require(w==1||w==128);
    if(string(argv[1])=="lmdb")run<Lmdb>(argv[2],w);
    else {require(string(argv[1])=="rocksdb");run<Rocks>(argv[2],w);}
}
