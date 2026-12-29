// Same stdin trace and timing boundaries as examples/five/points.rs.
namespace pinned {
template<class Store> void points(const char* path,U width){
    require(width==1 || width==19 || width==99);
    vector<U> trace(steps*(width+1)),expected(count),answers(steps*width),times(steps*width);
    for(auto& k:trace)require(bool(cin>>k) && k<count);
    vector<pair<U,U>> batches(steps);
    auto elapsed=[](auto t){return chrono::duration_cast<chrono::nanoseconds>(Clock::now()-t).count();};
    auto db=make_unique<Store>(path);
    db->write(0,count,0);
    for(U i=0;i<steps;i++){
        auto line=trace.data()+i*(width+1);
        auto start=Clock::now();
        db->write(line[0],1,i+1);
        auto write=elapsed(start);
        start=Clock::now();
        auto tx=db->pin();
        for(U j=0;j<width;j++){
            U key=line[j+1];
            auto t=Clock::now();
            auto v=db->point(tx,key);
            times[i*width+j]=elapsed(t);
            answers[i*width+j]=v;
        }
        db->release(tx);
        batches[i]={write,elapsed(start)};
        expected[line[0]]=i+1;
        for(U j=0;j<width;j++)require(answers[i*width+j]==expected[line[j+1]]);
    }
    db.reset();
    db=make_unique<Store>(path);
    auto tx=db->pin();
    for(U i=0;i<count;i++)require(db->point(tx,i)==expected[i]);
    db->release(tx);
    cout<<"0,0\n";
    for(U i=0;i<steps;i++){
        cout<<batches[i].first<<","<<batches[i].second;
        for(U j=0;j<width;j++)cout<<","<<times[i*width+j];
        cout<<"\n";
    }
}
}
