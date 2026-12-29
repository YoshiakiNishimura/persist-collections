// Included after the base adapters. MDB_NOTLS permits simultaneous old and new
// reader slots on this thread. The database handle is shared across transactions.
namespace pinned {
using Rows=vector<pair<U,U>>;
constexpr U steps=128, stride=128, count=steps*stride;
struct LM {
    MDB_env* env{};
    MDB_dbi db{};
    explicit LM(const char* path){
        check(mdb_env_create(&env));
        check(mdb_env_set_mapsize(env,512ULL<<20));
        check(mdb_env_open(env,path,MDB_NOTLS,0600));
        MDB_txn* tx;
        check(mdb_txn_begin(env,nullptr,MDB_RDONLY,&tx));
        check(mdb_dbi_open(tx,nullptr,0,&db));
        check(mdb_txn_commit(tx));
    }
    ~LM(){mdb_env_close(env);}
    void write(U start,U n,U v){
        MDB_txn* tx;
        check(mdb_txn_begin(env,nullptr,0,&tx));
        for(U i=start;i<start+n;i++){
            U a=htobe64(i),b=htobe64(v);
            MDB_val k{8,&a},val{8,&b};
            check(mdb_put(tx,db,&k,&val,0));
        }
        check(mdb_txn_commit(tx));
    }
    MDB_txn* pin(){
        MDB_txn* tx;
        check(mdb_txn_begin(env,nullptr,MDB_RDONLY,&tx));
        return tx;
    }
    void release(MDB_txn* tx){mdb_txn_abort(tx);}
    U point(MDB_txn* tx,U key){
        U a=htobe64(key);
        MDB_val k{8,&a},v{};
        check(mdb_get(tx,db,&k,&v));
        return decode(v.mv_data,v.mv_size);
    }
    Rows range(MDB_txn* tx,U key,U width){
        MDB_cursor* c;
        check(mdb_cursor_open(tx,db,&c));
        Rows out;
        U a=htobe64(key);
        MDB_val k{8,&a},v{};
        for(U i=0;i<width;i++){
            check(mdb_cursor_get(c,&k,&v,i?MDB_NEXT:MDB_SET_RANGE));
            out.emplace_back(decode(k.mv_data,k.mv_size),decode(v.mv_data,v.mv_size));
        }
        mdb_cursor_close(c);
        return out;
    }
};
struct RD:Rocks {
    using Rocks::Rocks;
    void write(U start,U n,U v){
        transaction(true,[&](auto put){for(U i=start;i<start+n;i++)put(i,v);});
    }
    auto pin(){return db->GetSnapshot();}
    void release(const rocksdb::Snapshot* s){db->ReleaseSnapshot(s);}
    U point(const rocksdb::Snapshot* s,U key){
        rocksdb::ReadOptions ro;
        ro.snapshot=s;
        U a=htobe64(key);
        string val;
        check(db->Get(ro,rocksdb::Slice((char*)&a,8),&val));
        return decode(val.data(),val.size());
    }
    Rows range(const rocksdb::Snapshot* s,U key,U width){
        rocksdb::ReadOptions ro;
        ro.snapshot=s;
        unique_ptr<rocksdb::Iterator> it(db->NewIterator(ro));
        U a=htobe64(key);
        Rows out;
        for(it->Seek(rocksdb::Slice((char*)&a,8));it->Valid()&&out.size()<width;it->Next()){
            auto k=it->key(),v=it->value();
            out.emplace_back(decode(k.data(),k.size()),decode(v.data(),v.size()));
        }
        check(it->status());
        return out;
    }
};
template<class Store> void run(const char* path,U width){
    require(width==16||width==stride);
    auto elapsed=[](auto t){return chrono::duration_cast<chrono::nanoseconds>(Clock::now()-t).count();};
    vector<array<U,4>> samples;
    samples.reserve(steps);
    auto db=make_unique<Store>(path);
    db->write(0,count,0);
    for(U i=0;i<steps;i++){
        U k=(i*79+17)%steps*stride;
        auto start=Clock::now();
        auto old=db->pin();
        require(db->point(old,k)==0);
        U pin=elapsed(start);
        auto t=Clock::now();
        db->write(k,1,1);
        U commit=elapsed(t);
        t=Clock::now();
        auto fresh=db->pin();
        U x=db->point(old,k);
        auto a=db->range(old,k,width);
        U y=db->point(fresh,k);
        auto b=db->range(fresh,k,width);
        db->release(fresh);
        db->release(old);
        U read=elapsed(t);
        samples.push_back({static_cast<U>(elapsed(start)),pin,commit,read});
        require(x==0&&y==1&&a.size()==width&&b.size()==width);
        for(U j=0;j<width;j++){
            require(a[j]==make_pair(k+j,U(0)));
            require(b[j]==make_pair(k+j,U(j==0)));
        }
    }
    db.reset();
    auto start=Clock::now();
    db=make_unique<Store>(path);
    cout<<elapsed(start)<<'\n';
    auto final=db->pin();
    for(U i=0;i<count;i++)require(db->point(final,i)==U(i%stride==0));
    db->release(final);
    for(auto [wall,pin,commit,read]:samples)cout<<wall<<","<<pin<<","<<commit<<","<<read<<"\n";
}
}
