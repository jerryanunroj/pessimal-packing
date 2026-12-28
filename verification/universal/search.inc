// Heuristic proposal of up to twelve tests. The generator tries its own
// exact::Geometry::close first. check.cpp verifies every proposal afresh.
long long calls=0,rejects=0;
bool close_exact(const exact::Box& box,const exact::Geometry& g,exact::Z cap){
    Box b;
    for(int i=0;i<7;i++)b[i]=I(box.b[i].l/double(exact::Q),box.b[i].h/double(exact::Q));
    AxisProof proposals;
    span::probe(proposals,b,box.size());
    if(!proposals.m)return false;
    exact::Hint hints[12];int cnt=0;
    auto solve=[&](double extra){
        Pricing pr;
        const double threshold=cap/double(exact::P);
        if(pr.solve(proposals.rows,proposals.m,threshold+extra,60)<=threshold)return false;
        cnt=0;
        for(int j=0;j<12;j++){
            int i=pr.selected[j];
            if(i<0||i>=proposals.m)continue;
            double w=pr.mult[j]*proposals.weights[i];
            if(!(w>1.e-8&&w<128.))continue;
            auto h=proposals.hint[i];
            h.weight=llround(exact::P*w);
            if(h.weight>0)hints[cnt++]=h;
        }
        return true;
    };
    for(int i=0;i<box.size();i++){
        exact::Result r;
        if(!g.upper(i,r)||-r.reward>=cap)continue;
        int n=proposals.m++;
        proposals.rows[n].m[i]=-1.;
        proposals.rows[n].v=r.reward/(double)exact::P;
        proposals.weights[n]=1.;
        proposals.hint[n]={};
        proposals.hint[n].mode=2;
        proposals.hint[n].i=i;
    }
    if(!solve(.0001))return false;
    calls++;
    bool ok=g.close(hints,cnt,cap);
    if(!ok){
        rejects++;
        int m=0;
        for(int i=0;i<proposals.m;i++){
            exact::Result r;
            if(!g.verify(proposals.hint[i],r))continue;
            for(int j=0;j<12;j++)proposals.rows[m].m[j]=r.w[j]/(double)exact::P;
            proposals.rows[m].v=r.reward/(double)exact::P;
            proposals.weights[m]=1.;
            proposals.hint[m++]=proposals.hint[i];
        }
        proposals.m=m;
        ok=solve(1000.)&&g.close(hints,cnt,cap);
    }
    if(ok)evidence::leaf(hints,cnt);
    return ok;
}
int parts=1,part=0;
long long visits=0,geometric=0,leaves=0;
int md=0; double start;
constexpr int importance[7]={32,20,20,15,30,15,30};
bool traverse(const exact::Target& T,exact::Box box,int depth){
    if(!box.oct&&depth==0&&parts!=1){
        auto& q=box.b[0];auto v=q.length();auto a=q.l;
        q={a+v*part/parts,a+v*(part+1)/parts};
    }
    ++visits;
    if(depth>md&&depth>=44){
        fprintf(stderr,"depth %d after %lld at",depth,visits);
        for(auto [l,h]:box.b)fprintf(stderr," %.8f",(l+h)*0.5/exact::Q);
        fprintf(stderr,"\n");
    }
    md=max(md,depth);
    if((visits&262143)==0)fprintf(stderr,"%lld nodes, depth %d, %lld closed, %lld skipped certificates, %.2f s\n",visits,md,leaves,rejects,clock()/double(CLOCKS_PER_SEC)-start);
    if(!T.contract(box)){evidence::byte(0); geometric++;return true;}
    exact::Geometry g(box);
    if(close_exact(box,g,T.cap(box))){leaves++;return true;}
    int axis=0;exact::Z w=0;
    for(int j=0;j<7;j++){
        exact::Z width=box.b[j].length();
        if(width>1&&width*importance[j]>w){axis=j;w=width*importance[j];}
    }
    if(!w||depth>150){
        fprintf(stderr,"INCOMPLETE depth %d. Remaining box (units 1/%lld)\n",depth,(long long)exact::Q);
        for(auto [l,h]:box.b)fprintf(stderr," %lld %lld\n",(long long)l,(long long)h);
        return false;
    }
    evidence::byte(1+axis);
    auto next=box;
    box.b[axis].h=next.b[axis].l=(box.b[axis].l+box.b[axis].h)/2;
    return traverse(T,box,depth+1)&&traverse(T,next,depth+1);
}
int main(int argc,char** argv){
    start=clock()/double(CLOCKS_PER_SEC);
    exact::Target T(argc>1?atoi(argv[1]):880,argc>2?atoi(argv[2]):1447500);
    if(argc==5){
        part=atoi(argv[3]);parts=atoi(argv[4]);
        assert(0<=part&&part<parts&&parts<=256);
    }
    bool ok=true;
    for(bool high:{true,false}){
        if(argc==4&&atoi(argv[3])!=high)continue;
        if(high&&T.t<=875)continue;
        ok=traverse(T,T.initial(high),0);
        if(!ok)break;
    }
#ifdef STREAM
    if(fflush(stdout)||ferror(stdout))return 2;
    FILE *report=stderr;
#else
    FILE *report=stdout;
#endif
    fprintf(report,"%s T=%lld/1000 nodes=%lld geometric=%lld certificates=%lld rejected=%lld max_depth=%d CPU=%.3f\n",ok?(argc>3?"PART":"PASS"):"INCOMPLETE",(long long)T.t,visits,geometric,leaves,rejects,md,clock()/double(CLOCKS_PER_SEC)-start);
    return !ok;
}
