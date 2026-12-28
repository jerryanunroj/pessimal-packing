// Affine forms and quadratic evaluation for arbitrary angular tests.
namespace span {
struct Lin {
    double c=0,z[7]={};
    Lin(double t=0):c(t){}
    Lin(I v,int j):c(v.mid()){z[j]=v.w()*.5;}
    Lin operator*(double t)const{
        Lin r(c*t);
        for(int j=0;j<7;j++)r.z[j]=z[j]*t;
        return r;
    }
    Lin operator+(const Lin& o)const{
        Lin r(c+o.c);
        for(int j=0;j<7;j++)r.z[j]=z[j]+o.z[j];
        return r;
    }
    Lin operator-(const Lin& o)const{
        Lin r(c-o.c);
        for(int j=0;j<7;j++)r.z[j]=z[j]-o.z[j];
        return r;
    }
    double rad()const{double s=0;for(double x:z)s+=abs(x);return s;}
    I value(double extra=0)const{double r=rad()+extra;return {c-r,c+r};}
};
struct LV {
    Lin x,y;
    LV operator+(const LV& b)const{return {x+b.x,y+b.y};}
    LV operator-(const LV& b)const{return {x-b.x,y-b.y};}
    LV operator*(double t)const{return {x*t,y*t};}
    V value()const{return {x.value(),y.value()};}
    double det(const LV& w)const{return x.c*w.y.c-y.c*w.x.c;}
    LV mid()const{return {x.c,y.c};}
};
struct Form {
    Lin x;
    double err=0;
    Form(Lin c=0):x(c){}
    Form& add(const LV& a,const LV& b,double t=1.){
        auto q=a.x*b.y.c-a.y*b.x.c+b.y*a.x.c-b.x*a.y.c;
        q.c=a.det(b);
        x=x+q*t;
        err+=abs(t)*(a.x.rad()*b.y.rad()+a.y.rad()*b.x.rad());
        return *this;
    }
    I value()const{return x.value(err);}
};
I det(const LV& a,const LV& b){return Form().add(a,b).value();}
bool solve(const LV& x,const LV& y,const LV& z,I& a,I& b){
    // Determine a x + b y = z, require a,b nonnegative
    const double d=x.det(y);
    if(abs(d)<1e-8)return false;
    double A=z.det(y)/d,B=x.det(z)/d;
    if(A< -1e-10||B< -1e-10)return false;
    I D=det(x,y);
    if(d<0)D=0-D;
    if(D.l<1e-8)return false;
    LV t=z-x*A-y*B;
    double e=(d<0?-1.:1.);
    a=A+det(t,y)*e/D;b=B+det(x,t)*e/D;
    if(a.l<0||b.l<0){
        a=det(z,y)*e/D;b=det(x,z)*e/D;
    }
    return a.l>=0&&b.l>=0&&a.h<100&&b.h<100;
}
struct Body{
    LV p[12],e[12];
    Lin d;int n;
    Body(const Box& box,int n0):n(n0){
        Lin r[7];
        for(int j=0;j<7;j++)r[j]=Lin(box[j],j);
        d=r[0];auto [_,x,y,a,b,c,h]=r;
        Lin u=d*.5;
        p[0]={a*(-1.),Lin(-1)-b};p[1]={.5,u*(-1.)};p[2]={x+u,y-.5};p[3]={x+h+1,y+c};
        p[4]={x+u,y+.5};p[5]={.5,u};p[6]={a*(-1.),Lin(1)-b};p[7]={-.5,u};
        p[8]={x-u,y+.5};p[9]={x+h-1,y+c};p[10]={x-u,y-.5};p[11]={-.5,u*(-1.)};
        if(n==8)for(int j=0;j<8;j++)p[j]=p[j+j/2+1];
        for(int j=0;j<n;j++)e[j]=p[(j+1)%n]-p[j];
    }
    bool chord(const LV& x,int l,int r,int sg,Test& m,Form& cost,double& err,double& C)const{
        I a,b;
        if(!solve(e[l],e[r],x*(-sg),a,b))return false;
        m.m[l]+=a.h;m.m[r]+=b.h;
        LV w=p[r]-p[l]-x*.5;
        double D=e[l].det(e[r]);
        double s=w.det(e[r])/D,t=w.det(e[l])/D;
        m.frac[sg>0?0:2]=s;m.frac[sg>0?1:3]=t;
        LV L=p[l]+e[l]*s,R=p[r]+e[r]*t;
        LV dr=R-L-x*.5;
        const double beta=b.mid();
        cost.add(x,L,sg).add(dr,e[r],beta);
        I de=det(dr,e[r]);
        err+=max(abs(de.l),abs(de.h))*b.w()*.5;
        C+=.5*(det(x,e[r])*b).l;
        return true;
    }
    bool one(int i,int k,int l,int r,int u,int v,double t,Test& out)const{
        if(t<0||t>1)return false;
        LV x=p[i]-p[k]+e[i]*t;
        Form f(d*(-2.));double err=0,C=0;
        if(!chord(x,l,r,1,out,f,err,C)||!chord(x,u,v,-1,out,f,err,C))return false;
        double H=-f.value().h-err;
        if(H<=0)return false;
        double scale=max(0.,2*d.value().h-C);
        I width=det(x,e[i]);
        if(width.l<=1e-6)return false;
        double add=scale/width.l;
        double best=0;Test keep;
        for(int aa:{1,2,3})for(int bb:{0,1,2}){
            int a=(k+n-aa)%n,b=(k+bb)%n;
            I A,B;
            if(!solve(e[a],e[b],e[i]*-1.,A,B))continue;
            double cost=0.;
            if(aa>1)cost+=A.h*max(0.,det(p[a]-p[k],e[a]).h);
            if(bb>0)cost+=B.h*max(0.,det(p[b]-p[k],e[b]).h);
            Test h=out;
            h.m[i]+=add;h.m[a]+=A.h*add;h.m[b]+=B.h*add;
            h.v=H-cost*add;
            if(h.v>best*h.largest()){
                keep=h;keep.a=a;keep.b=b;best=h.v/h.largest();
            }
        }
        for(int l:{0,-1}){
            int b=(k+n+l)%n,a=(b+n-1)%n,c=(b+1)%n;
            LV z=e[i]*(-1.);
            I db=det(z,e[b]);
            if(db.l>0||db.h<0)continue;
            I dl=det(e[a],e[b]),du=det(e[b],e[c]);
            if(dl.l<=1e-8||du.l<=1e-8)continue;
            I B1=det(e[a],z)/dl,B2=det(z,e[c])/du;
            if(B1.l<0||B2.l<0)continue;
            double A=db.h/dl.l,C1=-db.l/du.l,B=max(B1.h,B2.h);
            auto X=e[b].x.value(),Y=e[b].y.value();
            bool big=abs(X.mid())>abs(Y.mid());
            I b0=big?X:Y;
            if(b0.l*b0.h>0){
                I q0=big?z.x.value():z.y.value();
                I q1=big?e[a].x.value():e[a].y.value();
                I q2=big?e[c].x.value():e[c].y.value();
                b0=b0.l>0?b0:0-b0;
                if((big?X.mid():Y.mid())<0){q0=0-q0;q1=0-q1;q2=0-q2;}
                B=min(B,(q0.h+max({0.,-A*q1.l,-C1*q2.l}))/b0.l);
            }
            double cost=l<0?A*dl.h:C1*du.h;
            Test h=out;h.m[i]+=add;h.m[a]+=A*add;h.m[b]+=B*add;h.m[c]+=C1*add;
            h.v=H-cost*add;
            if(h.v>best*h.largest()){keep=h;keep.mode=1;keep.b=b;best=h.v/h.largest();}
        }
        out=keep;
        return best>1e-8;
    }
};
namespace shadow {
#include "guide.cpp"
}
void probe(AxisProof& proof,const Box& box,int n0,int limit=42){
    Body p(box,n0);
    shadow::V v[12];double f[180*12];
    for(int j=0;j<n0;j++)v[j]={p.p[j].x.c,p.p[j].y.c};
    int n=shadow::poly(n0,v,180,f);
    if(n<=0)return;
    int k[180];for(int i=0;i<n;i++)k[i]=i;
    sort(k,k+n,[&](int i,int j){return f[12*i]<f[12*j];});
    for(int j=0;j<min(n,limit);j++){
        Test out;double *x=f+12*k[j];
        if(p.one(x[1],x[2],x[3],x[4],x[5],x[6],x[7],out))proof.append(out,x);
    }
}
}
