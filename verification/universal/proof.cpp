// Synchronized inscribed rectangles. Only integer checks can close a box.
#include <cmath>
#include <iostream>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <array>
#include <ctime>
#include <vector>
using namespace std;
struct I {
 double l,h;
 I(double a=0):l(a),h(a) {}
 I(double a,double b):l(a),h(b){}
 double mid()const {return (l+h)*.5;}
 double w()const {return h-l;}
 bool cut(double a, double b){l=max(l,a);h=min(h,b);return l<=h;}
};
using Box=array<I,7>;
// Parameters in the article: D, x >= y >= 0, a, b, c, h.
struct V { I x,y; };
I operator-(I a,I b){return {a.l-b.h,a.h-b.l};}
I operator*(I a,I b){
    double u=a.l*b.l,v=a.l*b.h,w=a.h*b.l,x=a.h*b.h;
    return {min(min(u,v),min(w,x)),max(max(u,v),max(w,x))};
}
I operator+(I a,I b){return {a.l+b.l,a.h+b.h};}
I operator/(I a,I b){assert(b.l>0);return a*I(1/b.h,1/b.l);}

#include "verify.hpp"
struct Test{
 double m[12]={},v=0;
 int mode=0,a=0,b=0;
 double frac[4]={};
 double largest()const{return *max_element(m,m+12);}
};
#include "pack.hpp"
struct AxisProof{
    int m=0;
    Test rows[320];
    exact::Hint hint[320]{};
    double weights[320];
    void append(const Test& Q,const double* x){
        using namespace exact;
        if(m>=300)return;
        double v=Q.largest();
        if(!(Q.v>1e-10&&v>1e-10&&v<=1e5))return;
        for(int i=0;i<8;i++)if(!isfinite(x[i])||abs(x[i])>1e4)return;
        for(double z:Q.frac)if(!isfinite(z)||abs(z)>4)return;
        Test& r=rows[m];
        r.v=Q.v/v;
        for(int j=0;j<12;j++)r.m[j]=Q.m[j]/v;
        weights[m]=1./v;
        auto& h=hint[m++];
        h.i=int(x[1]);h.k=int(x[2]);h.l=int(x[3]);h.r=int(x[4]);h.u=int(x[5]);h.v=int(x[6]);
        h.t=llround(G*x[7]);
        for(int i=0;i<4;i++)h.fractions[i]=llround(G*Q.frac[i]);
        h.mode=Q.mode;h.a=Q.a;h.b=Q.b;
    }
};
#include "forms.hpp"
#include "emit.hpp"
#include "search.inc"
