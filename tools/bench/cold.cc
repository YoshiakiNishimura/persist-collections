// Linux fixed-size random point reads. Pair with examples/cold.rs.
#include <rocksdb/db.h>
#include <rocksdb/cache.h>
#include <rocksdb/table.h>
#include <lmdb.h>
#include <endian.h>
#include <algorithm>
#include <chrono>
#include <cstring>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using Clock=chrono::steady_clock;
constexpr U N=1<<18;
static void check(int rc){if(rc)throw runtime_error(mdb_strerror(rc));}
static void check(const rocksdb::Status& s){if(!s.ok())throw runtime_error(s.ToString());}
static string value(U k){
    string v(1024,0);
    for(U i=0;i<128;i++){
        U x=htole64(k*131+i);
        memcpy(v.data()+8*i,&x,8);
    }
    return v;
}
static U io_bytes(){
    ifstream io("/proc/self/io");
    string name;
    U size;
    while(io>>name>>size)if(name=="read_bytes:")return size;
    throw runtime_error("no read_bytes");
}
template<class Batch> void batches(Batch read_batch){
    const U count=stoull(getenv("PC_PROBES")?getenv("PC_PROBES"):"2048");
    const U width=stoull(getenv("PC_BATCH_SIZE"));
    const U second=stoull(getenv("PC_SECOND_SEED")?getenv("PC_SECOND_SEED"):"17");
    if(!count || count>N || !width || count%width) throw runtime_error("invalid batch");
    const U n=count/width;
    const bool reorder=getenv("PC_SORT_KEYS")!=nullptr;
    for(U state : {U{17},second}){
        U before=io_bytes();
        vector<U> times;
        for(U j=0;j<n;j++){
            vector<U> keys(width);
            for(auto& k:keys){
                state=state*6364136223846793005ULL+1;
                k=state>>46;
            }
            auto start=Clock::now();
            vector<string> got;
            if(reorder){
                vector<U> order(width), sorted(width);
                iota(order.begin(),order.end(),0);
                sort(order.begin(),order.end(),[&](U a,U b){
                    return keys[a]==keys[b]?a<b:keys[a]<keys[b];
                });
                for(U i=0;i<width;i++)sorted[i]=keys[order[i]];
                auto rows=read_batch(sorted);
                if(rows.size()!=width)throw runtime_error("batch size");
                got.resize(width);
                for(U i=0;i<width;i++)got[order[i]]=move(rows[i]);
            }else got=read_batch(keys);
            times.push_back(chrono::duration_cast<chrono::nanoseconds>(Clock::now()-start).count());
            if(got.size()!=width) throw runtime_error("batch size");
            for(U i=0;i<width;i++)if(got[i]!=value(keys[i]))throw runtime_error("wrong batch value");
        }
        U bytes=io_bytes()-before;
        sort(times.begin(),times.end());
        cout<<accumulate(times.begin(),times.end(),U{0})<<","<<times[(n-1)/2]<<","<<times[(n*99-1)/100]<<","<<times[(n*999-1)/1000]<<","<<bytes<<endl;
    }
}
template<class Get> void probe(Get get){
    if(getenv("PC_BATCH_SIZE")){
        batches([&](const vector<U>& keys){
            vector<string> out;
            out.reserve(keys.size());
            for(auto k:keys)out.push_back(get(k));
            return out;
        });
        return;
    }
    const char* probes=getenv("PC_PROBES");
    const U count=probes?stoull(probes):2048;
    if(!count || count>N)throw runtime_error("probe count out of range");
    const U second=stoull(getenv("PC_SECOND_SEED")?getenv("PC_SECOND_SEED"):"17");
    vector<U> trace;
    if(const char* path=getenv("PC_POINT_TRACE")){
        ifstream input(path);
        trace.resize(2*count);
        for(U& k:trace)if(!(input>>k)||k>=N)throw runtime_error("invalid point trace");
        string extra;
        if(input>>extra)throw runtime_error("trailing point trace data");
    }
    size_t cursor=0;
    for(U state : {U{17},second}){
        vector<U> times;
        times.reserve(count);
        U before=io_bytes();
        for(U i=0;i<count;i++){
            state=state*6364136223846793005ULL+1;
            U k=trace.empty()?state>>46:trace[cursor++];
            auto start=Clock::now();
            auto got=get(k);
            times.push_back(chrono::duration_cast<chrono::nanoseconds>(Clock::now()-start).count());
            if(got!=value(k))throw runtime_error("wrong value");
        }
        U bytes=io_bytes()-before;
        sort(times.begin(),times.end());
        cout<<accumulate(times.begin(),times.end(),U{0})<<","<<times[(count-1)/2]<<","<<times[(count*99-1)/100]<<","<<times[(count*999-1)/1000]<<","<<bytes<<endl;
    }
    if(getenv("PC_LIVE_ANON")){
        ifstream status("/proc/self/status");
        string field;
        while(status>>field){
            if(field=="RssAnon:"){
                U kib;
                if(status>>kib){cout<<kib<<endl;return;}
                break;
            }
            getline(status,field);
        }
        throw runtime_error("missing anonymous RSS");
    }
}
static string key(U k){
    U x=htobe64(k);
    return string(reinterpret_cast<char*>(&x),8);
}
int main(int argc,char** argv){
    if(argc!=4)return 1;
    bool load=string(argv[3])=="load";
    const bool profile=string(argv[3])=="profile";
    const U before=profile?io_bytes():0;
    auto start=Clock::now();
    auto opened=[&](){
        if(profile){
            auto ns=chrono::duration_cast<chrono::nanoseconds>(Clock::now()-start).count();
            cout<<ns<<","<<(io_bytes()-before)<<endl;
        }
    };
    if(string(argv[1])=="lmdb" || string(argv[1])=="lmdb-random"){
        MDB_env* env;
        check(mdb_env_create(&env));
        check(mdb_env_set_mapsize(env,2ULL<<30));
        check(mdb_env_open(env,argv[2],string(argv[1])=="lmdb-random"?MDB_NORDAHEAD:0,0600));
        MDB_txn* tx;
        MDB_dbi db;
        check(mdb_txn_begin(env,nullptr,load?0:MDB_RDONLY,&tx));
        check(mdb_dbi_open(tx,nullptr,0,&db));
        if(load){
            for(U i=0;i<N;i++){
                auto k=key(i),v=value(i);
                MDB_val a{k.size(),k.data()},b{v.size(),v.data()};
                check(mdb_put(tx,db,&a,&b,MDB_APPEND));
            }
            check(mdb_txn_commit(tx));
        }else{
            opened();
            probe([&](U i){
                auto k=key(i);
                MDB_val a{k.size(),k.data()},b{};
                check(mdb_get(tx,db,&a,&b));
                return string(static_cast<char*>(b.mv_data),b.mv_size);
            });
            mdb_txn_abort(tx);
        }
        mdb_env_close(env);
    }else if(string(argv[1])=="rocksdb"){
        rocksdb::Options opts;
        opts.create_if_missing=load;
        opts.compression=rocksdb::kNoCompression;
        rocksdb::BlockBasedTableOptions table;
        table.block_cache=rocksdb::NewLRUCache(4<<20);
        opts.table_factory.reset(rocksdb::NewBlockBasedTableFactory(table));
        rocksdb::DB* raw=nullptr;
        check(rocksdb::DB::Open(opts,argv[2],&raw));
        unique_ptr<rocksdb::DB> db(raw);
        if(load){
            rocksdb::WriteOptions wo;
            wo.sync=true;
            for(U i=0;i<N;i+=8192){
                rocksdb::WriteBatch b;
                for(U k=i;k<i+8192;k++)check(b.Put(key(k),value(k)));
                check(db->Write(wo,&b));
            }
            check(db->Flush(rocksdb::FlushOptions{}));
            check(db->CompactRange(rocksdb::CompactRangeOptions{},nullptr,nullptr));
        }else{
            rocksdb::ReadOptions ro;
            opened();
            if(getenv("PC_BATCH_SIZE")){
                batches([&](const vector<U>& keys){
                    vector<string> storage, out;
                    storage.reserve(keys.size());
                    for(auto k:keys)storage.push_back(key(k));
                    vector<rocksdb::Slice> slice(storage.begin(),storage.end());
                    auto status=db->MultiGet(ro,slice,&out);
                    if(status.size()!=keys.size())throw runtime_error("missing status");
                    for(auto& s:status)check(s);
                    return out;
                });
            }else probe([&](U i){string v;check(db->Get(ro,key(i),&v));return v;});
        }
        check(db->Close());
    }else return 1;
}
