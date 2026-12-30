#include <unistd.h>
#include <cstdlib>
// Linux single-writer registration: two uniqueness probes, one durable batch.
#include <rocksdb/db.h>
#include <lmdb.h>
#include <array>
#include <chrono>
#include <iostream>
#include <memory>
#include <optional>
#include <stdexcept>
#include <vector>
using namespace std;
using namespace chrono;
using Tx = array<pair<string,string>,8>;
using Clock = steady_clock;
void check(int rc) { if(rc) throw runtime_error(mdb_strerror(rc)); }
void check(const rocksdb::Status& s) { if(!s.ok()) throw runtime_error(s.ToString()); }
void require(bool ok) { if(!ok) throw runtime_error("registration mismatch"); }
using Rows = vector<pair<string,string>>;
template<class Scan> void scans(const vector<Tx>& data,Scan scan){
    uint32_t seed=0;
    for(int i=0;i<4;i++) seed=(seed<<8)|static_cast<unsigned char>(data[0][0].second[i]);
    vector<array<long long,3>> times;
    for(int pass=0;pass<2;pass++){
        times.clear();
        for(int j=0;j<256;j++) for(int width:{1,8,32,256}){
            seed=seed*1664525u+1013904223u;
            size_t i=(uint64_t(seed)*(data.size()+1-width))>>32;
            auto start=Clock::now();
            auto rows=scan(data[i][0].first,data[i+width-1][0].first,width);
            auto ns=duration_cast<nanoseconds>(Clock::now()-start).count();
            times.push_back({width,static_cast<long long>(i),ns});
            require(rows.size()==size_t(width));
            for(size_t k=0;k<rows.size();k++) require(rows[k]==data[i+k][0]);
        }
    }
    for(auto [n,i,t]:times) cout<<n<<','<<i<<','<<t<<'\n';
}
struct Rocks {
    void drain(){
        rocksdb::FlushOptions opt;
        opt.wait=true;
        check(db->Flush(opt));
    }
    void ranges(const vector<Tx>& data){
        unique_ptr<rocksdb::Iterator> it(db->NewIterator(rocksdb::ReadOptions{}));
        scans(data,[&](const string& lo,const string& hi,int n){
            Rows out; out.reserve(n);
            for(it->Seek(lo);it->Valid() && it->key().compare(hi)<=0;it->Next())
                out.emplace_back(it->key().ToString(),it->value().ToString());
            check(it->status());
            return out;
        });
    }
    unique_ptr<rocksdb::DB> db;
    explicit Rocks(const char* path,bool create){
        rocksdb::Options opt;
        opt.create_if_missing=create;
        opt.compression=rocksdb::kNoCompression;
        rocksdb::DB* raw=nullptr;
        check(rocksdb::DB::Open(opt,path,&raw));
        db.reset(raw);
    }
    optional<string> get(const string& key){
        string v;
        auto st=db->Get(rocksdb::ReadOptions{},key,&v);
        if(st.IsNotFound()) return nullopt;
        check(st);
        return v;
    }
    bool put(const Tx* group,size_t n){
        for(size_t j=0;j<n;j++) if(get(group[j][0].first)||get(group[j][1].first)) return false;
        rocksdb::WriteBatch b;
        for(size_t j=0;j<n;j++) for(auto& [k,v]:group[j]) check(b.Put(k,v));
        rocksdb::WriteOptions opt;
        opt.sync=true;
        check(db->Write(opt,&b));
        return true;
    }
    void close(){ check(db->Close()); }
};
struct Lmdb {
    void drain(){}
    void ranges(const vector<Tx>& data){
        MDB_txn* tx;
        check(mdb_txn_begin(env,nullptr,MDB_RDONLY,&tx));
        MDB_cursor* c;
        check(mdb_cursor_open(tx,table,&c));
        scans(data,[&](const string& lo,const string& hi,int n){
            Rows out; out.reserve(n);
            auto k=bytes(lo),end=bytes(hi);
            MDB_val v;
            int rc=mdb_cursor_get(c,&k,&v,MDB_SET_RANGE);
            while(!rc && mdb_cmp(tx,table,&k,&end)<=0){
                out.emplace_back(string(static_cast<char*>(k.mv_data),k.mv_size),
                                 string(static_cast<char*>(v.mv_data),v.mv_size));
                rc=mdb_cursor_get(c,&k,&v,MDB_NEXT);
            }
            if(rc!=MDB_NOTFOUND) check(rc);
            return out;
        });
        mdb_cursor_close(c);
        mdb_txn_abort(tx);
    }
    MDB_env* env;
    MDB_dbi table;
    explicit Lmdb(const char* path,bool create){
        check(mdb_env_create(&env));
        check(mdb_env_set_mapsize(env,1ULL<<30));
        check(mdb_env_open(env,path,create?0:MDB_RDONLY,0600));
        MDB_txn* tx;
        check(mdb_txn_begin(env,nullptr,MDB_RDONLY,&tx));
        check(mdb_dbi_open(tx,nullptr,0,&table));
        check(mdb_txn_commit(tx));
    }
    static MDB_val bytes(const string& s){return {s.size(),const_cast<char*>(s.data())};}
    optional<string> get(const string& key){
        MDB_txn* tx;
        check(mdb_txn_begin(env,nullptr,MDB_RDONLY,&tx));
        auto k=bytes(key);
        MDB_val v;
        int rc=mdb_get(tx,table,&k,&v);
        optional<string> result;
        if(rc!=MDB_NOTFOUND){
            check(rc);
            result.emplace(static_cast<char*>(v.mv_data),v.mv_size);
        }
        mdb_txn_abort(tx);
        return result;
    }
    bool put(const Tx* group,size_t n){
        MDB_txn* tx;
        check(mdb_txn_begin(env,nullptr,0,&tx));
        for(size_t j=0;j<n;j++) for(size_t i=0;i<2;i++){
            auto k=bytes(group[j][i].first);
            MDB_val v;
            int rc=mdb_get(tx,table,&k,&v);
            if(!rc){mdb_txn_abort(tx);return false;}
            if(rc!=MDB_NOTFOUND) check(rc);
        }
        for(size_t j=0;j<n;j++) for(auto& [key,value]:group[j]){
            auto k=bytes(key),v=bytes(value);
            check(mdb_put(tx,table,&k,&v,0));
        }
        check(mdb_txn_commit(tx));
        return true;
    }
    void close(){mdb_env_close(env);}
};
#ifdef REGISTER_THREADS
extern "C" void queue_run(void*, bool(*)(void*,size_t,size_t),size_t,size_t,size_t);
#endif
template<class Store> void run(const char* path,const vector<Tx>& data,bool verify){
    auto start_open=Clock::now();
    Store db(path,!verify);
    if(verify){
        if(getenv("REGISTER_RANGE")) db.ranges(data);
        if(getenv("REGISTER_EXIT")){
            for(size_t j=0;j<34;j++){
                size_t i=j==0?0:j==1?data.size()-1:((j-2)*173+19)%data.size();
                require(db.get(data[i][0].first)==data[i][0].second);
            }
            cout<<duration_cast<nanoseconds>(Clock::now()-start_open).count()<<endl;
        }
        for(auto& tx:data) for(auto& [k,v]:tx) require(db.get(k)==v);
    }else{
        vector<pair<long long,long long>> times;
        auto env=getenv("REGISTER_WIDTH");
        size_t n=env?stoul(env):1;
        require(n && data.size()%n==0);
#ifdef REGISTER_THREADS
        if(auto clients=getenv("REGISTER_CLIENTS")){
            struct Owner { Store& db; const vector<Tx>& rows; } owner{db,data};
            queue_run(&owner, [](void* ptr,size_t i,size_t j) noexcept {
                auto& o=*static_cast<Owner*>(ptr);
                if(i>=j || j>o.rows.size()) return false;
                try {return o.db.put(o.rows.data()+i,j-i);}
                catch(...) {return false;}
            }, data.size(),stoul(clients),n);
            abort();
        }
#endif
        if(getenv("REGISTER_FIFO")){
            vector<long long> ends;
            ends.reserve(data.size()/n);
            auto clock=Clock::now();
            for(size_t g=0;g<data.size();g+=n){
                require(db.put(&data[g],n));
                ends.push_back(duration_cast<nanoseconds>(Clock::now()-clock).count());
            }
            for(auto end:ends) cout<<end<<'\n';
            cout<<"ready"<<endl;
            for(;;) pause();
        }
        for(size_t g=0;g<data.size();g+=n){
            auto start=Clock::now();
            require(db.put(&data[g],n));
            auto end=Clock::now();
            long long reads=0;
            for(size_t i=g;i<g+n;i++){
                auto& old=data[(i*7919+17)%(i+1)];
                auto begin=Clock::now();
                auto v=db.get(old[0].first);
                reads+=duration_cast<nanoseconds>(Clock::now()-begin).count();
                require(v==old[0].second);
            }
            times.emplace_back(duration_cast<nanoseconds>(end-start).count(),reads);
        }
        if(auto mode=getenv("REGISTER_EXIT")){
            if(string(mode)=="kill"){
                cout<<"ready"<<endl;
                for(;;) pause();
            }
            require(string(mode)=="close");
            db.close();
            return;
        }
        auto bad=data.front();
        bad[0].first=string(8,'\xff');
        require(!db.put(&bad,1)&&!db.get(bad[0].first)&&!db.put(data.data(),1));
        if(getenv("REGISTER_DRAIN")){
            auto start=Clock::now();
            db.drain();
            cout<<duration_cast<nanoseconds>(Clock::now()-start).count()<<endl;
        }
        for(auto [w,q]:times) cout<<w<<','<<q<<'\n';
    }
    db.close();
}
int main(int argc,char** argv){
    require(argc==5);
    vector<Tx> data(stoul(argv[3]));
    require(!data.empty());
    for(auto& tx:data) for(size_t i=0;i<8;i++){
        auto& [k,v]=tx[i];
        k.resize(8);
        v.resize(i==0?1024:8);
        cin.read(k.data(),k.size());
        cin.read(v.data(),v.size());
        require(cin.good());
    }
    require(cin.peek()==EOF);
    bool verify=string(argv[4])=="verify";
    require(verify||string(argv[4])=="load");
    if(string(argv[1])=="lmdb") run<Lmdb>(argv[2],data,verify);
    else if(string(argv[1])=="rocksdb") run<Rocks>(argv[2],data,verify);
    else return 1;
}
