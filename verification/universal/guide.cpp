#include <algorithm>
#include <cmath>
#include <vector>
struct V {
    double x,y;
    V operator+(V b) const{return {x+b.x,y+b.y};}
    V operator-(V b) const{return {x-b.x,y-b.y};}
    V operator*(double t) const{return {x*t,y*t};}
    double det(V b) const{return x*b.y-y*b.x;}
};
struct Chord {
    int l,r;
    double lo,hi;
    V q, dq;
    // q(t) = p_l + a(t)e_l,  q(t)+X(t)/2 = p_r+b(t)e_r
};
inline bool range(double a, double da, double &lo, double &hi) {
    if (std::abs(da)<1e-15) return a>=-1e-13&&a<=1+1e-13;
    double t0=-a/da, t1=(1-a)/da;
    if (t0>t1) std::swap(t0,t1);
    lo=std::max(lo,t0); hi=std::min(hi,t1);
    return hi > lo + 1e-13;
}
// Suggest minima of piecewise quadratic expressions for a polygon.
// Parallel edges and degenerate cases may be skipped. Exhaustiveness of
// this proposal step is unnecessary since only verified rows are used.
int poly(int n,const V *p,int capacity,double *output) {
    std::vector<V> e(n);
    double area=0;
    for (int i=0;i<n;i++) {
        e[i]=p[(i+1)%n]-p[i];
        area+=.5*p[i].det(e[i]);
    }
    std::vector<Chord> above,below;
    int out=0;
    for(int i=0;i<n;i++) {
        int opposite=-1; double furthest=-1;
        for(int k=0;k<n;k++) {
            double d=e[i].det(p[k]-p[i]);
            if(d>furthest){furthest=d;opposite=k;}
        }
        V x=p[i]-p[opposite], y=e[i];
        above.clear();below.clear();
        for(int l=0;l<n;l++)for(int r=0;r<n;r++)if(l!=r) {
            double D=e[l].det(e[r]);
            if(std::abs(D)<1e-18)continue;
            V w=p[r]-p[l]-x*.5;
            double a=w.det(e[r])/D,da=-.5*y.det(e[r])/D;
            double lo=0,hi=1;
            if(!range(a,da,lo,hi))continue;
            double b=w.det(e[l])/D,db=-.5*y.det(e[l])/D;
            if(!range(b,db,lo,hi))continue;
            (D<0?above:below).push_back({l,r,lo,hi,p[l]+e[l]*a,e[l]*da});
        }
        for (auto u:above)for(auto v:below){
            double lo=std::max(u.lo,v.lo),hi=std::min(u.hi,v.hi);
            if(hi<=lo+1e-13)continue;
            V q=u.q-v.q, dq=u.dq-v.dq;
            // det(x+ty,q+t*dq)
            double B=y.det(q)+x.det(dq), C=y.det(dq);
            double t=C>0? std::max(lo,std::min(hi,-.5*B/C)) : ((B+C*(hi+lo)>0)?lo:hi);
            V X=x+y*t;
            double H=X.det(q+dq*t), z=H/area;
            if(out>=capacity)return -1;
            double *o=output+(out++)*12;
            o[0]=z;o[1]=i;o[2]=opposite;o[3]=u.l;o[4]=u.r;o[5]=v.l;o[6]=v.r;
            o[7]=t;o[8]=lo;o[9]=hi;o[10]=(2*C*t+B)/area;o[11]=C/area;

        }
    }
    return out;
}
