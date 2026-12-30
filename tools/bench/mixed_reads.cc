// Linux, C++17. Same keys, values, and query order as examples/mixed_reads.rs.
#include <cstring>
#include <unordered_set>
#include <rocksdb/db.h>
#include <rocksdb/cache.h>
#include <rocksdb/table.h>
#include <lmdb.h>
#include <array>
#include <chrono>
#include <endian.h>
#include <iostream>
#include <fstream>
#include <memory>
#include <stdexcept>
#include <vector>
using namespace std;
using Rows=vector<pair<string,string>>;
using Clock=chrono::steady_clock;
const uint64_t count_rows=getenv("MIXED_LARGE")?262144:32768;
constexpr uint64_t width=32;
void check(int rc){if(rc)throw runtime_error(mdb_strerror(rc));}
void check(const rocksdb::Status& s){if(!s.ok())throw runtime_error(s.ToString());}
string key(uint64_t i){
    auto v=htobe64(i);
    return string(reinterpret_cast<char*>(&v),8);
}
string value(uint64_t i){
    auto v=htole64(i);
    static const bool skew=getenv("RANGE_SKEW")!=nullptr;
    string out(skew?(i<count_rows/2?512:1536):1024,0);
    for(size_t j=0;j<out.size();j+=8) memcpy(out.data()+j,&v,8);
    return out;
}
template<class Query> void pairs(Clock::time_point open,uint32_t seed, Query query){
    auto setup=chrono::duration_cast<chrono::nanoseconds>(Clock::now()-open).count();
    if(auto path=getenv("RANGE_REPEAT")){
        ifstream input(path);
        vector<uint64_t> ids;
        for(uint64_t id; input>>id;) ids.push_back(id);
        if(!input.eof() || ids.empty()) throw runtime_error("invalid trace");
        vector<pair<uint64_t,uint64_t>> samples;
        const int passes=getenv("RANGE_INDEPENDENT")?1:3;
        samples.reserve(passes*ids.size());
        for(int pass=0;pass<passes;pass++) for(auto id:ids){
            auto k=key(id);
            auto t=Clock::now();
            auto out=query(k,k,1);
            samples.emplace_back(id,chrono::duration_cast<chrono::nanoseconds>(Clock::now()-t).count());
            if(out!=Rows{{k,value(id)}})throw runtime_error("bad point");
        }
        cout<<"open,"<<setup<<'\n';
        for(auto [id,t]:samples)cout<<id<<','<<t<<'\n';
        return;
    }
    if(getenv("STARTUP_POINTS")){
        unordered_set<uint64_t> seen;
        vector<pair<uint64_t,uint64_t>> times;
        while(times.size()<1024){
            seed=seed*1664525u+1013904223u;
            auto id=(uint64_t(seed)*count_rows)>>32;
            if(!seen.insert(id).second)continue;
            auto k=key(id);
            auto t=Clock::now();
            auto out=query(k,k,1);
            times.emplace_back(id,chrono::duration_cast<chrono::nanoseconds>(Clock::now()-t).count());
            if(out!=Rows{{k,value(id)}})throw runtime_error("bad point");
        }
        cout<<"open,"<<setup<<'\n';
        for(auto [id,t]:times)cout<<id<<','<<t<<'\n';
        return;
    }
    vector<array<uint64_t,3>> samples;
    if(getenv("COLD_RANGES")){
        const bool variable=getenv("RANGE_VARIABLE")!=nullptr;
        const uint64_t slot=variable?128:width;
        const uint64_t sizes[]={8,32,128};
        const auto mix=getenv("RANGE_MIX");
        const int step=mix?stoi(mix):0;
        if(getenv("RANGE_PROFILE"))cerr<<"BEGIN,"<<setup<<endl;
        for(int j=0;j<(mix?301:(variable?130:129));j++){
            const auto n=mix ? (step && j && j%step==0 ? sizes[(j/step-1)%3] : 1)
                             : (variable?sizes[j%3]:width);
            seed=seed*1664525u+1013904223u;
            auto first=(uint64_t(seed)%(count_rows/slot))*slot;
            auto lo=key(first),hi=key(first+n-1);
            auto t=Clock::now();
            auto rows=query(lo,hi,n);
            auto ns=chrono::duration_cast<chrono::nanoseconds>(Clock::now()-t).count();
            samples.push_back({n,first,uint64_t(ns)});
            if(rows.size()!=n)throw runtime_error("range count");
            for(size_t k=0;k<n;k++)if(rows[k]!=make_pair(key(first+k),value(first+k)))throw runtime_error("bad row");
        }
        if(getenv("RANGE_PROFILE"))cerr<<"END"<<endl;
        for(auto [n,k,t]:samples)cout<<n<<','<<k<<','<<t<<'\n';
        return;
    }
    if(getenv("RANGE_SWEEP")){
        const auto initial=seed;
        const uint64_t widths[]={1,8,32,128,0};
        for(int pass=0;pass<2;pass++){
            seed=initial;samples.clear();
            for(int j=0;j<512;j++){
                seed=seed*1664525u+1013904223u;
                auto first=(uint64_t(seed)*(count_rows-127))>>32;
                for(int i=0;i<5;i++){
                    auto code=widths[(i+j)%5],n=code?code:32;
                    auto lo=key(first),hi=key(first+n-1);
                    auto t=Clock::now();
                    Rows rows;
                    if(code)rows=query(lo,hi,n);
                    else{
                        rows.reserve(32);
                        for(auto id=first;id<first+n;id++){
                            auto k=key(id);
                            auto point=query(k,k,1);
                            if(point.size()!=1)throw runtime_error("point count");
                            rows.push_back(move(point.front()));
                        }
                    }
                    auto ns=chrono::duration_cast<chrono::nanoseconds>(Clock::now()-t).count();
                    samples.push_back({code,first,uint64_t(ns)});
                    if(rows.size()!=n)throw runtime_error("range count");
                    for(size_t k=0;k<n;k++)if(rows[k]!=make_pair(key(first+k),value(first+k)))throw runtime_error("bad row");
                }
            }
        }
        for(auto [n,k,t]:samples)cout<<n<<','<<k<<','<<t<<'\n';
        return;
    }
    samples.reserve(8192);
    for(int pass=0;pass<2;pass++){
        samples.clear();
        for(int j=0;j<4096;j++) for(uint64_t n:{uint64_t(1),width}){
            seed=seed*1664525u+1013904223u;
            uint64_t first=(uint64_t(seed)*(count_rows+1-n))>>32;
            auto lo=key(first),hi=key(first+n-1);
            auto start=Clock::now();
            auto rows=query(lo,hi,n);
            auto ns=chrono::duration_cast<chrono::nanoseconds>(Clock::now()-start).count();
            samples.push_back({n,first,uint64_t(ns)});
            if(rows.size()!=n) throw runtime_error("wrong count");
            for(size_t s=0;s<n;s++) if(rows[s].first!=key(first+s)||rows[s].second!=value(first+s))
                throw runtime_error("wrong key or value");
        }
    }
    for(auto [n,k,t]:samples)cout<<n<<','<<k<<','<<t<<'\n';
}
MDB_val bytes(const string& s){return {s.size(),const_cast<char*>(s.data())};}
int main(int argc,char** argv){
    if(argc!=5)return 1;
    uint32_t seed=stoul(argv[3]);
    size_t budget=stoul(argv[4])<<20;
    auto open=Clock::now();
    if(string(argv[1])=="lmdb"){
        MDB_env* env;
        check(mdb_env_create(&env));
        check(mdb_env_set_mapsize(env,1ULL<<30));
        check(mdb_env_open(env,argv[2],seed?(MDB_RDONLY|(getenv("STARTUP_NORDAHEAD")?MDB_NORDAHEAD:0)):0,0600));
        MDB_txn* tx;
        MDB_dbi db;
        check(mdb_txn_begin(env,nullptr,seed?MDB_RDONLY:0,&tx));
        check(mdb_dbi_open(tx,nullptr,0,&db));
        if(!seed){
            for(uint64_t i=0;i<count_rows;i++){
                auto a=key(i),b=value(i);
                auto k=bytes(a),v=bytes(b);
                check(mdb_put(tx,db,&k,&v,MDB_APPEND));
            }
            check(mdb_txn_commit(tx));
        }else{
            MDB_cursor* cur;
            check(mdb_cursor_open(tx,db,&cur));
            pairs(open,seed,[&](const string& lo,const string& hi,uint64_t n){
                Rows out;out.reserve(n);
                auto k=bytes(lo),end=bytes(hi);
                MDB_val v;
                if(n==1){
                    check(mdb_get(tx,db,&k,&v));
                    out.emplace_back(lo,string(static_cast<char*>(v.mv_data),v.mv_size));
                }else{
                    int rc=mdb_cursor_get(cur,&k,&v,MDB_SET_RANGE);
                    while(!rc && mdb_cmp(tx,db,&k,&end)<=0){
                        out.emplace_back(string(static_cast<char*>(k.mv_data),k.mv_size),
                                         string(static_cast<char*>(v.mv_data),v.mv_size));
                        rc=mdb_cursor_get(cur,&k,&v,MDB_NEXT);
                    }
                    if(rc!=MDB_NOTFOUND)check(rc);
                }
                return out;
            });
            mdb_cursor_close(cur);
            mdb_txn_abort(tx);
        }
        mdb_env_close(env);
    }else if(string(argv[1])=="rocksdb"){
        rocksdb::Options o;
        rocksdb::BlockBasedTableOptions table;
        table.block_cache=rocksdb::NewLRUCache(budget);
        o.table_factory.reset(rocksdb::NewBlockBasedTableFactory(table));
        o.compression=rocksdb::kNoCompression;
        o.create_if_missing=!seed;
        rocksdb::DB* raw=nullptr;
        check(rocksdb::DB::Open(o,argv[2],&raw));
        unique_ptr<rocksdb::DB> db(raw);
        if(!seed){
            rocksdb::WriteBatch b;
            for(uint64_t i=0;i<count_rows;i++)check(b.Put(key(i),value(i)));
            rocksdb::WriteOptions w;w.sync=true;
            check(db->Write(w,&b));
            rocksdb::FlushOptions f;f.wait=true;
            check(db->Flush(f));
        }else{
            rocksdb::ReadOptions r;
            r.snapshot=db->GetSnapshot();
            unique_ptr<rocksdb::Iterator> it(db->NewIterator(r));
            pairs(open,seed,[&](const string& lo,const string& hi,uint64_t n){
                Rows out;out.reserve(n);
                if(n==1){
                    string v;check(db->Get(r,lo,&v));out.emplace_back(lo,move(v));
                }else{
                    for(it->Seek(lo);it->Valid()&&it->key().compare(hi)<=0;it->Next())
                        out.emplace_back(it->key().ToString(),it->value().ToString());
                    check(it->status());
                }
                return out;
            });
            it.reset();
            db->ReleaseSnapshot(r.snapshot);
        }
        check(db->Close());
    }else return 1;
}
