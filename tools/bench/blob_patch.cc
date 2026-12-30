#include <rocksdb/db.h>
#include <lmdb.h>
#include <chrono>
#include <endian.h>
#include <iostream>
#include <memory>
#include <vector>
#include <cstring>
#include <fstream>
#include <cstdlib>
using namespace std;
using namespace std::chrono;
using U=uint64_t;
void check(int status){ if(status) throw runtime_error(mdb_strerror(status)); }
void check(const rocksdb::Status& status){ if(!status.ok()) throw runtime_error(status.ToString()); }
string key(U k){ U n=htobe64(k); return string(reinterpret_cast<char*>(&n),8); }
struct Rocks {
    unique_ptr<rocksdb::DB> db;
    explicit Rocks(char* path,bool create){
        rocksdb::Options opt;
        opt.create_if_missing=create;
        opt.compression=rocksdb::kNoCompression;
        rocksdb::DB* raw=nullptr;
        check(rocksdb::DB::Open(opt,path,&raw));
        db.reset(raw);
    }
    string read(U k){
        string data;
        check(db->Get(rocksdb::ReadOptions{},key(k),&data));
        return data;
    }
    void write(U k,const char* data,U n,U size){
        rocksdb::WriteBatch batch;
        for(U i=0;i<n;i+=size)
            check(batch.Put(key(k++),rocksdb::Slice(data+i,size)));
        rocksdb::WriteOptions opt;
        opt.sync=true;
        check(db->Write(opt,&batch));
    }
};
struct Lmdb {
    MDB_env* env=nullptr;
    Lmdb(char* path,bool){
        check(mdb_env_create(&env));
        check(mdb_env_set_mapsize(env,512ULL<<20));
        check(mdb_env_open(env,path,0,0600));
    }
    ~Lmdb(){mdb_env_close(env);}
    string read(U k){
        MDB_txn* tx;
        MDB_dbi db;
        check(mdb_txn_begin(env,nullptr,MDB_RDONLY,&tx));
        check(mdb_dbi_open(tx,nullptr,0,&db));
        U id=htobe64(k);
        MDB_val a{8,&id},v{};
        check(mdb_get(tx,db,&a,&v));
        string data(static_cast<char*>(v.mv_data),v.mv_size);
        mdb_txn_abort(tx);
        return data;
    }
    void write(U k,const char* data,U n,U size){
        MDB_txn* tx;
        MDB_dbi db;
        check(mdb_txn_begin(env,nullptr,0,&tx));
        check(mdb_dbi_open(tx,nullptr,0,&db));
        for(U i=0;i<n;i+=size){
            U id=htobe64(k++);
            MDB_val a{8,&id},v{size,const_cast<char*>(data+i)};
            check(mdb_put(tx,db,&a,&v,0));
        }
        check(mdb_txn_commit(tx));
    }
};
template<class Store> int run(char** argv){
    U size=stoull(argv[3]),total=stoull(argv[4]),patch=stoull(argv[5]);
    if(!size||!total||!patch||total%size||(size%patch && patch%size))return 2;
    string input((istreambuf_iterator<char>(cin)),{});
    Store db(argv[2],!input.empty());
    if(input.empty()){
        for(U i=0;i<total/size;i++)cout<<db.read(i);
        return 0;
    }
    if(input.size()<total||(input.size()-total)%(8+patch))return 3;
    db.write(0,input.data(),total,size);
    vector<U> times;
    vector<U> probes;
    string trace;
    U offset=0,count=0;
    if(auto path=getenv("PC_MIX_TRACE")){
        ifstream in(path,ios::binary);
        if(!in||!getenv("PC_MIX_COUNT"))return 6;
        trace.assign(istreambuf_iterator<char>(in),{});
        count=stoull(getenv("PC_MIX_COUNT"));
    }
    for(U i=total;i<input.size();i+=8+patch){
        U pos;
        memcpy(&pos,input.data()+i,8);
        pos=le64toh(pos);
        if(pos>=total||pos%patch||patch>total-pos)return 4;
        U k=pos/size;
        const char* src=input.data()+i+8;
        auto t=steady_clock::now();
        if(size<=patch)db.write(k,src,patch,size);
        else{
            auto v=db.read(k);
            if(v.size()!=size)return 5;
            memcpy(v.data()+pos%size,src,patch);
            db.write(k,v.data(),size,size);
        }
        times.push_back(duration_cast<nanoseconds>(steady_clock::now()-t).count());
        for(U j=0;j<count;j++){
            if(trace.size()-offset<8+size)return 7;
            U id; memcpy(&id,trace.data()+offset,8);
            auto start=steady_clock::now();
            auto value=db.read(le64toh(id));
            probes.push_back(duration_cast<nanoseconds>(steady_clock::now()-start).count());
            if(trace.compare(offset+8,size,value)!=0)return 8;
            offset+=8+size;
        }
    }
    if(offset!=trace.size())return 9;
    for(auto t:probes)cerr<<t<<"\n";
    for(auto t:times)cout<<t<<'\n';
    return 0;
}
int main(int argc,char** argv){
    if(argc!=6)return 1;
    if(string(argv[1])=="lmdb")return run<Lmdb>(argv);
    if(string(argv[1])=="rocksdb")return run<Rocks>(argv);
    return 1;
}
