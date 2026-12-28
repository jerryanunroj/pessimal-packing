// Closed subdivisions and geometric restrictions in units of 1/Q.
#pragma once
#include <cstdint>
#include <algorithm>
#include <array>
#include <cstdio>
#include <cassert>
#ifdef NDEBUG
#error "Keep checks enabled"
#endif
namespace exact {
using std::max;
using std::min;
using Z=int64_t;
using W=__int128_t;
constexpr Z Q=1<<22;                         // box endpoints
constexpr Z P=1<<23;                         // coefficients
constexpr Z G=1<<13;                         // interpolation fractions
constexpr Z U=8*Q*G;                         // affine form coordinates
constexpr W U2=W(U)*U;

struct Range{
    Z l,h;
    bool cut(Z a,Z b){
        l=max(l,a);h=min(h,b);
        return l<=h;
    }
    Z length() const {return h-l;}
};
struct Box {
    Range b[7];
    bool oct=false;
    int size() const {return oct?8:12;}
};
struct Target{
    // T = t/1000. L = l/1000000 is below the smaller root.
    Z t,l;
    Target(Z a,Z b):t(a),l(b){
        assert(869<=a&&a<=892&&b>=1300000&&b<2000*a);
        assert(b*b+3000000000000LL>4000*a*b);
    }
    Box initial(bool high)const{
        Z e=Q-l*Q/2000000;
        Box x{};
        x.oct=high;
        x.b[0]=high?Range{2*Q,9*Q/4}:Range{l*Q/1000000,2*Q};
        x.b[1]=x.b[2]={0,high?5*Q/8:Q/2};
        if(!high){
            x.b[3]=x.b[5]={-Q/2,Q/2};
            x.b[4]=x.b[6]={-e,e};
        }
        return x;
    }
    // Round up P times max(4TD - 2 area of the mandatory polygon).
    Z cap(const Box& b)const {
        Z u=(4*t-(b.oct?2000:0))*Q;
        Z k=std::clamp(u,2000*b.b[0].l,2000*b.b[0].h);
        W top=W(k)*(2*u-k) + W(b.oct?1:-3)*4000000*Q*Q;
        W bot=W(4000000)*Q*Q;
        if(top<0)return -1;
        return Z((P*top+bot-1)/bot);
    }
    static Z quot(Z a,Z b){assert(a>=0&&b>0);return (a+b-1)/b;}
    static Z low(Range a,int i){return i>0?a.l:-a.h;}
    static Z high(Range a,int i){return i>0?a.h:-a.l;}
    static bool tighten_upper(Range& a,int i,Z t){
        return i>0?a.cut(a.l,t):a.cut(-t,a.h);
    }
    static bool side(Range& x,Range& y,Range& a,Range& b,Range s,Range r){
        if(!b.cut(-r.h,r.h))return false;
        for(int i:{1,-1})for(int j:{1,-1}){
            // (s+i x)(r+j b) <= (s+j y)(1/2+i a)
            Z z=max(Z(0),s.l+low(x,i)),k=max(Z(0),r.l+low(b,j));
            Z v=s.h+high(y,j),u=Q/2+high(a,i);
            if(v<0||u<0||z*k>v*u)return false;
            if(z>0&&!tighten_upper(b,j,quot(u*v,z)-r.l))return false;
            if(k>0&&!tighten_upper(x,i,quot(u*v,k)-s.l))return false;
            if(v>0&&!tighten_upper(a,-i,Q/2-z*k/v))return false;
            if(u>0&&!tighten_upper(y,-j,s.h-z*k/u))return false;
        }
        return true;
    }
    bool contract(Box& box)const{
        auto &[d,x,y,a,b,c,h]=box.b;
        Range s={(d.l-Q)/2,(d.h-Q+1)/2};
        Range r={Q-(d.h+1)/2,Q-d.l/2};
        for(int k=0;k<2;k++){
            if(!x.cut(max(Z(0),y.l),s.h)||!y.cut(0,x.h))return false;
            if(!box.oct&&(!side(x,y,a,b,s,r)||!side(y,x,c,h,s,r)))return false;
        }
        return cap(box)>=0;
    }
};
} // namespace exact
