// Integer checker. All geometric and covering decisions use integers.
// Choices made in the guide are only proposals and enter through Hint.
#pragma once
#include "shapes.hpp"
namespace exact {
constexpr W absw(W n){return n<0?-n:n;}
constexpr Z limit=128*P;
struct Hint {
    int i,k,l,r,u,v;            // diameter edge, opposite point, chord edges
    Z t;                        // diameter interpolation in units 1/G
    Z fractions[4];            // reference chord points in units 1/G
    int mode;                   // 0 two edges or 1 three edges
    int a,b;                    // ray indices (central index b for mode 1)
    Z weight;                   // nonnegative multiplier
};
struct Line {
    Z c=0, d[7]={};             // c+sum d_j z_j, |z_j|<=1
    Line(Z k=0):c(k){}
    Line(Range a,int j):c((a.l+a.h)*4*G){d[j]=(a.h-a.l)*4*G;}
    Line operator+(const Line& w)const{
        Line y(c+w.c);
        for(int j=0;j<7;j++)y.d[j]=d[j]+w.d[j];
        return y;
    }
    Line operator-(const Line& w)const{
        Line y(c-w.c);
        for(int j=0;j<7;j++)y.d[j]=d[j]-w.d[j];
        return y;
    }
    template<Z denom> Line scaled(Z k)const{
        assert(c%denom==0);
        Line y((c/denom)*k);
        for(int j=0;j<7;j++){
            assert(d[j]%denom==0);
            y.d[j]=(d[j]/denom)*k;
        }
        return y;
    }
    Z radius()const{Z v=0;for(auto n:d)v+=n<0?-n:n;return v;}
    Range bounds()const{Z r=radius();return {c-r,c+r};}
};
struct Vec {
    Line x,y;
    Vec operator+(const Vec& b)const{return {x+b.x,y+b.y};}
    Vec operator-(const Vec& b)const{return {x-b.x,y-b.y};}
    Vec operator-()const{return {Line(0)-x,Line(0)-y};}
    template<Z denom> Vec scaled(Z k)const{return {x.scaled<denom>(k),y.scaled<denom>(k)};}
};
struct Span {W l,h;};
struct Poly {
    W c=0, d[7]={},err=0;
    Poly()=default;
    Poly(const Vec& a,const Vec& b){
        c=W(a.x.c)*b.y.c-W(a.y.c)*b.x.c;
        for(int j=0;j<7;j++)d[j]=W(a.x.c)*b.y.d[j]+W(a.x.d[j])*b.y.c
                               -W(a.y.c)*b.x.d[j]-W(a.y.d[j])*b.x.c;
        err=W(a.x.radius())*b.y.radius()+W(a.y.radius())*b.x.radius();
    }
    void add(const Poly& b,Z k){
        c+=b.c*k;err+=b.err*absw(k);
        for(int j=0;j<7;j++)d[j]+=b.d[j]*k;
    }
    Span bounds()const{
        W w=err;for(W z:d)w+=absw(z);
        return {c-w,c+w};
    }
};
// Quotient P*n/d of two determinants, retaining cancellation at box center.
bool ratio(const Poly& n,const Poly& d,Range& v){
    Span den=d.bounds(),num=n.bounds();
    if(den.l<=0||num.l<0||n.c>128*d.c)return false;
    Z b=Z(P*n.c/d.c);
    Poly rem;
    rem.add(n,P);rem.add(d,-b);
    auto q=rem.bounds();
    W lo=max(P*num.l/den.h, W(b)-max(W(0),den.l-1-q.l)/den.l);
    W hi=min((P*num.h+den.l-1)/den.l, W(b)+(max(W(0),q.h)+den.l-1)/den.l);
    if(lo<0||hi<lo||hi>limit)return false;
    v={Z(lo),Z(hi)};
    return true;
}
// Certify z = A*x+B*y throughout the box with A,B>=0.
bool cone(const Vec& x,const Vec& y,const Vec& z,Range& a,Range& b){
    Poly den(x,y);
    if(den.c>0)return ratio(Poly(z,y),den,a)&&ratio(Poly(x,z),den,b);
    Poly opp(y,x);
    return ratio(Poly(y,z),opp,a)&&ratio(Poly(z,x),opp,b);
}
struct Result {
    Z w[12]={}, reward=0;
    void clear(){for(Z& v:w)v=0;reward=0;}
};
struct Geometry {
    int n;
    Vec p[12],e[12];
    Line D;
    explicit Geometry(const Box& box):n(box.size()){
        Line z[7];
        for(int j=0;j<7;j++)z[j]=Line(box.b[j],j);
        auto [d,x,y,a,b,c,h]=z;
        D=d;auto u=d.scaled<2>(1);
        p[0]={Line(0)-a,Line(-U)-b}; p[1]={U/2,Line(0)-u};
        p[2]={x+u,y-U/2}; p[3]={x+h+U,y+c};
        p[4]={x+u,y+U/2}; p[5]={U/2,u};
        p[6]={Line(0)-a,Line(U)-b}; p[7]={-U/2,u};
        p[8]={x-u,y+U/2}; p[9]={x+h-U,y+c};
        p[10]={x-u,y-U/2};p[11]={-U/2,Line(0)-u};
        if(n==8)for(int j=0;j<8;j++)p[j]=p[j+j/2+1];
        for(int j=0;j<n;j++)e[j]=p[(j+1)%n]-p[j];
    }
    bool chord(const Vec& X,int l,int r,int sg,Z s,Z t,Result& row,Poly& F,W& C)const{
        if(absw(s)>4*G||absw(t)>4*G)return false;
        Range left,right;
        if(!cone(e[l],e[r],sg>0?-X:X,left,right))return false;
        row.w[l]+=left.h;row.w[r]+=right.h;
        Vec A=p[l]+e[l].scaled<G>(s),B=p[r]+e[r].scaled<G>(t);
        Vec delta=B-A-X.scaled<2>(1);
        Poly B0(delta,e[r]);
        Z b=(right.l+right.h)/2;
        F.add(Poly(X,A),sg*P);F.add(B0,b);
        Span tr=B0.bounds();
        F.err+=max(absw(tr.l),absw(tr.h))*(right.h-b);
        W v=Poly(X,e[r]).bounds().l;
        C+=v*(v<0?right.h:right.l);
        return true;
    }
    // Cost of using a nonincident opposite edge.
    W gap(int k,int j)const{
        if(j==k||(j+1)%n==k)return 0;
        return max(W(0),Poly(p[j]-p[k],e[j]).bounds().h);
    }
    bool ray(const Vec& z,const Hint& t,Result& q,W& cost)const {
        if(t.mode==0){
            Range v,w;
            if(!cone(e[t.a],e[t.b],z,v,w))return false;
            q.w[t.a]+=v.h;q.w[t.b]+=w.h;
            cost=gap(t.k,t.a)*v.h+gap(t.k,t.b)*w.h;
            return true;
        }
        // At a possible parallelism use two cones with one common ray.
        int b=t.b,a=(b+n-1)%n,c=(b+1)%n;
        auto l=Poly(e[a],e[b]).bounds(),u=Poly(e[b],e[c]).bounds();
        if(l.l<=0||u.l<=0)return false;
        auto s=Poly(z,e[b]).bounds();
        auto j=Poly(e[a],z).bounds(),k=Poly(z,e[c]).bounds();
        if(j.l<0||k.l<0)return false;
        W A=(P*max(W(0),s.h)+l.l-1)/l.l;
        W C=(P*max(W(0),-s.l)+u.l-1)/u.l;
        W B=max((P*j.h+l.l-1)/l.l,(P*k.h+u.l-1)/u.l);
        if(A>limit||C>limit)return false;
        for(int v:{0,1}){
            auto coord=[&](const Vec& Y){return (v?Y.y:Y.x).bounds();};
            Range rb=coord(e[b]);
            if(rb.l<=0&&rb.h>=0)continue;
            int sign=rb.l>0?1:-1;
            auto lower=[&](Range r){return sign==1?r.l:-r.h;};
            auto upper=[&](Range r){return sign==1?r.h:-r.l;};
            Z den=lower(rb);
            W num=W(P)*upper(coord(z))+max({W(0),-A*lower(coord(e[a])),-C*lower(coord(e[c]))});
            if(num>=0)B=min(B,(num+den-1)/den);
        }
        if(B>limit)return false;
        q.w[a]=Z(A);q.w[b]=Z(B);q.w[c]=Z(C);
        cost=gap(t.k,b)*B+max(gap(t.k,a)*A,gap(t.k,c)*C);
        return true;
    }
    bool upper(int i,Result& r)const{
        if(i<0 || i>=n)return false;
        const Vec &a=e[(i+n-1)%n], &b=e[i], &c=e[(i+1)%n];
        W d=Poly(a,c).bounds().l;
        if(d<=0)return false;
        W s=max(W(0),Poly(a,b).bounds().h);
        W u=max(W(0),Poly(b,c).bounds().h);
        W v=(s*P+U2-1)/U2;
        if(v>limit)return false;
        W cap=(v*u+d-1)/d;
        if(cap>limit)return false;
        r.w[i]=-P;
        r.reward=-Z(cap);
        return true;
    }
    bool verify(const Hint& t,Result& r)const {
        if(t.mode==2)return upper(t.i,r);
        for(int j:{t.i,t.k,t.l,t.r,t.u,t.v,t.a,t.b})if(j<0||j>=n)return false;
        if(t.t<0||t.t>G)return false;
        Vec X=p[t.i]-p[t.k]+e[t.i].scaled<G>(t.t);
        Poly F;
        F.c=-W(2)*P*U*D.c;
        for(int j=0;j<7;j++)F.d[j]=-W(2)*P*U*D.d[j];
        W twiceC=0;
        if(!chord(X,t.l,t.r,1,t.fractions[0],t.fractions[1],r,F,twiceC)
            ||!chord(X,t.u,t.v,-1,t.fractions[2],t.fractions[3],r,F,twiceC))return false;
        W den=Poly(X,e[t.i]).bounds().l;
        if(den<=0)return false;
        W num=max(W(0),W(4)*P*U*D.bounds().h-twiceC);
        W price=(num+2*den-1)/(2*den);
        if(price>limit)return false;
        Result q;W cost=0;
        if(price&&!ray(-e[t.i],t,q,cost))return false;
        r.w[t.i]+=Z(price);
        for(int j=0;j<n;j++)r.w[j]+=Z((price*q.w[j]+P-1)/P);
        W loss=price*((cost+P-1)/P);
        W reward=-F.bounds().h-loss;
        if(reward<=0||reward/U2>limit)return false;
        r.reward=Z(reward/U2);
        return true;
    }
    bool close(const Hint* hints,int count,Z cap)const{
        assert(cap>=0&&count>=0&&count<=12);
        W sum=0,w[12]={};
        for(int k=0;k<count;k++){
            Z a=hints[k].weight;
            if(a<=0||a>limit)return false;
            Result r;
            if(!verify(hints[k],r))return false;
            sum+=W(a)*r.reward;
            for(int j=0;j<n;j++)w[j]+=W(a)*r.w[j];
        }
        return sum*P>max(W(0),*std::max_element(w,w+n))*cap;
    }
};
} // namespace exact
