// Independent proof reader for the universal packing bound T = 22/25.
// Build with checked signed arithmetic. No search code or floating point.
// The stream suggests only the tree shape, discrete tests and weights.
// Reconstruct all boxes and all inequalities from scratch.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <utility>

using std::min;
using std::max;
using std::array;
using N = __int128_t;
constexpr N Q = 1 << 22, P = 1 << 23, G = 1 << 13;
constexpr N U = 8*Q*G, U2 = U*U;
static_assert(579*579 - 4*22*579*16 + 3*400*400 > 0);
static_assert(579 < 2*22*16); // L = 579/400 below the smaller root

long long nodes, splits, geometric, leaves, tests, upper_tests;
int depth_seen, largest_bundle;

[[noreturn]] void reject(int line) {
    std::fprintf(stderr, "Rejected at node %lld, row %lld, check.cpp line %d\n",
                 nodes, tests, line);
    std::exit(1);
}
#define require(cond) do { if (!(cond)) reject(__LINE__); } while(false)
N mag(N a) { return a < 0 ? -a : a; }
N up(N a, N b) { require(a >= 0 && b > 0); return (a+b-1)/b; }

// All encoded words are nonnegative and little endian.
int byte() {
    int c = std::getchar();
    require(c != EOF);
    return c;
}
N word() {
    N result = 0, place = 1;
    for (int j = 0; j < 4; ++j) { result += place*byte(); place *= 256; }
    return result;
}
int edge(int n) { int i = byte(); require(i < n); return i; }

struct Interval {
    N lo, hi;
    bool meet(N l, N h) {
        lo = max(lo,l);
        hi = min(hi,h);
        return lo <= hi;
    }
    Interval sign(int i) const {
        return i > 0 ? *this : Interval{-hi,-lo};
    }
    bool at_most(int i, N a) { // i * value <= a
        return i > 0 ? meet(lo,a) : meet(-a,hi);
    }
};
using Box = array<Interval,7>; // D, x, y, a, b, c, h in units 1/Q

// Constrain (s+i*x)(r+j*b) <= (1/2+i*a)(s+j*y).
bool turns(Interval &x, Interval &y, Interval &a, Interval &b,
           Interval s, Interval r) {
    if (!b.meet(-r.hi,r.hi)) return false;
    for (int i : {1,-1}) for (int j : {1,-1}) {
        N A = max(N(0),s.lo+x.sign(i).lo);
        N B = max(N(0),r.lo+b.sign(j).lo);
        N C = Q/2+a.sign(i).hi, D = s.hi+y.sign(j).hi;
        if (C < 0 || D < 0 || A*B > C*D) return false;
        if (A && !b.at_most(j,up(C*D,A)-r.lo)) return false;
        if (B && !x.at_most(i,up(C*D,B)-s.lo)) return false;
        if (D && !a.at_most(-i,Q/2-A*B/D)) return false;
        if (C && !y.at_most(-j,s.hi-A*B/C)) return false;
    }
    return true;
}

// Negative returns exclude the box. Otherwise return ceil(P*max e).
N restrict_box(Box &box, int n) {
    auto &[d,x,y,a,b,c,h] = box;
    Interval s{(d.lo-Q)/2, up(d.hi-Q,2)};
    Interval r{Q-up(d.hi,2), Q-d.lo/2};
    for (int pass = 0; pass < 2; ++pass) {
        if (!x.meet(std::max(N(0),y.lo),s.hi) || !y.meet(0,x.hi)) return -1;
        if (n == 12 && (!turns(x,y,a,b,s,r) || !turns(y,x,c,h,s,r))) return -1;
    }
    // e(D) = 2*v*D - D^2 + k. Use the closest point to v.
    N v = (n == 12 ? 44 : 19)*Q, k = n == 12 ? -3 : 1;
    N t = std::clamp(v,25*d.lo,25*d.hi);
    N top = (2*v-t)*t + k*625*Q*Q;
    return top < 0 ? -1 : up(top*P,625*Q*Q);
}

Box root(int n, int part) {
    N left = 579*Q/400, width = 2*Q-left;
    N m = n == 12 ? Q/2 : 5*Q/8;
    N s = n == 12 ? Q/2 : 0, r = n == 12 ? Q-579*Q/800 : 0;
    Interval d = n == 12
        ? Interval{left+width*part/16,left+width*(part+1)/16}
        : Interval{2*Q,9*Q/4};
    return {d, Interval{0,m}, {0,m}, {-s,s}, {-r,r}, {-s,s}, {-r,r}};
}

// Affine form plus a symmetric error, on the unit cube [-1,1]^7.
// Values are scaled by U for positions and by U^2 for determinants.
struct Form {
    N c = 0, err = 0;
    array<N,7> d{};
    Form(N k=0) : c(k) {}
    Form(Interval I, int index) : c((I.lo+I.hi)*4*G) {
        d[index] = (I.hi-I.lo)*4*G;
    }
    N radius() const {
        N s = err;
        for (N a : d) s += mag(a);
        return s;
    }
    Interval range() const { N r = radius(); return {c-r,c+r}; }
    Form &add(const Form &f, N factor=1) {
        c += factor*f.c;
        err += mag(factor)*f.err;
        for (int j=0; j<7; ++j) d[j] += factor*f.d[j];
        return *this;
    }
    Form times(N a, N b=1) const {
        // Only exact divisions are used for affine coordinates.
        require(b>0 && c%b==0 && err==0);
        Form f(c/b*a);
        for (int j=0; j<7; ++j) {
            require(d[j]%b==0);
            f.d[j] = d[j]/b*a;
        }
        return f;
    }
};
Form operator+(Form f, const Form &g) { f.add(g); return f; }
Form operator-(Form f, const Form &g) { f.add(g,-1); return f; }
Form operator-(const Form &g) { return Form(0)-g; }
struct Vec {
    Form x,y;
    Vec times(N a, N b=1) const { return {x.times(a,b),y.times(a,b)}; }
};
Vec operator+(const Vec &a, const Vec &b) { return {a.x+b.x,a.y+b.y}; }
Vec operator-(const Vec &a, const Vec &b) { return {a.x-b.x,a.y-b.y}; }
Vec operator-(const Vec &a) { return {-a.x,-a.y}; }

Form det(const Vec &a, const Vec &b) {
    Form f(a.x.c*b.y.c - a.y.c*b.x.c);
    for (int j=0; j<7; ++j)
        f.d[j] = a.x.d[j]*b.y.c + a.x.c*b.y.d[j]
               - a.y.d[j]*b.x.c - a.y.c*b.x.d[j];
    f.err = a.x.radius()*b.y.radius() + a.y.radius()*b.x.radius();
    return f;
}

// Enclose P times a nonnegative ratio. Keep first-order cancellation
// by also evaluating the difference from its central integer estimate.
Interval ratio(const Form &p, const Form &q) {
    auto [a,b] = p.range();
    auto [c,d] = q.range();
    require(a>=0 && c>0);
    N z = P*p.c/q.c;
    Form residual;
    residual.add(p,P).add(q,-z);
    auto [l,h] = residual.range();
    N lo = max(P*a/d, z-up(max(N(0),-l),c));
    N hi = min(up(P*b,c), z+up(max(N(0),h),c));
    require(lo<=hi && hi<=128*P);
    return {lo,hi};
}
std::pair<Interval,Interval> coefficients(const Vec &z, const Vec &a, const Vec &b) {
    if (det(a,b).c > 0) return {ratio(det(z,b),det(a,b)),ratio(det(a,z),det(a,b))};
    return {ratio(det(b,z),det(b,a)),ratio(det(z,a),det(b,a))};
}


// The polygon and rows use the indexing in the paper. For n=8 we
// omit vertices 0,3,6,9 of the twelve-point list and close the gaps.
using Columns = array<N,12>;
struct Polygon {
    int n;
    Form D;
    array<Vec,12> p, e;
    Polygon(const Box &b, int size) : n(size), D(b[0],0) {
        Form x(b[1],1), y(b[2],2), a(b[3],3), v(b[4],4);
        Form c(b[5],5), h(b[6],6), d = D.times(1,2);
        array<Vec,12> points = {{
            {-a,-U-v}, {U/2,-d}, {x+d,y-U/2}, {x+h+U,y+c},
            {x+d,y+U/2}, {U/2,d}, {-a,U-v}, {-U/2,d},
            {x-d,y+U/2}, {x+h-U,y+c}, {x-d,y-U/2}, {-U/2,-d}
        }};
        int j=0;
        for (int i=0; i<12; ++i) if (size==12 || i%3!=0) p[j++]=points[i];
        require(j==n);
        for (int i=0; i<n; ++i) e[i]=p[(i+1)%n]-p[i];
    }
    N gap(int k, int j) const {
        if (k==j || k==(j+1)%n) return 0;
        return max(N(0),det(p[j]-p[k],e[j]).range().hi);
    }

    // Express z=-E_i using two edges, or either of two consecutive pairs.
    // q receives upper bounds scaled by P. Return the gap cost on P*U^2.
    N ray(const Vec &z, int k, int a, int b, int mode, Columns &q) const {
        if (mode==0) {
            auto [A,B] = coefficients(z,e[a],e[b]);
            q[a] = A.hi;
            q[b] = B.hi; // the nonzero determinant forces a != b
            return q[a]*gap(k,a)+q[b]*gap(k,b);
        }
        a=(b+n-1)%n;
        int c=(b+1)%n;
        N left=det(e[a],e[b]).range().lo, right=det(e[b],e[c]).range().lo;
        Interval ab=det(e[a],z).range(), bc=det(z,e[c]).range();
        Interval s=det(z,e[b]).range();
        require(left>0 && right>0 && ab.lo>=0 && bc.lo>=0);
        q[a]=up(P*max(N(0),s.hi),left);
        q[c]=up(P*max(N(0),-s.lo),right);
        q[b]=max(up(P*ab.hi,left),up(P*bc.hi,right));
        require(q[a]<=128*P && q[c]<=128*P);
        // At any point at most one outside coefficient is used.
        for (int axis : {0,1}) {
            auto coord = [axis](const Vec &u) { return (axis==0?u.x:u.y).range(); };
            int sign = coord(e[b]).lo>0 ? 1 : -1;
            N denom=coord(e[b]).sign(sign).lo;
            if (denom<=0) continue;
            N allowance=max({N(0),-q[a]*coord(e[a]).sign(sign).lo,
                                  -q[c]*coord(e[c]).sign(sign).lo});
            N top=P*coord(z).sign(sign).hi+allowance;
            require(top>=0);
            q[b]=min(q[b],up(top,denom));
        }
        require(q[b]<=128*P);
        return q[b]*gap(k,b)+max(q[a]*gap(k,a),q[c]*gap(k,c));
    }

    // Read a single proposed row. Output upper bounds on its coefficients
    // in m and a lower bound on its right side, both scaled by P.
    N read_row(Columns &m, N &weight) const {
        ++tests;
        int mode=byte(), i=edge(n);
        weight=word();
        require(mode<=2 && weight>0 && weight<=128*P);
        if (mode==2) {
            ++upper_tests;
            const Vec &a=e[(i+n-1)%n], &b=e[i], &c=e[(i+1)%n];
            N den=det(a,c).range().lo;
            require(den>0);
            N l=up(P*max(N(0),det(a,b).range().hi),U2);
            N r=max(N(0),det(b,c).range().hi);
            m[i]=-P;
            return -up(l*r,den);
        }

        int k=edge(n);
        int j[4];
        for (int &t : j) t=edge(n);
        int a=edge(n), b=edge(n);
        N t=word(), f[4];
        require(t<=G);
        for (N &w : f) { w=word()-4*G; require(mag(w)<=4*G); }
        Vec X=p[i]-p[k]+e[i].times(t,G);
        N W=det(X,e[i]).range().lo;
        require(W>0);

        Form excess=D.times(-2*P*U); // P*U^2 times L-2D after the loop
        N twiceC=0;                   // lower bound for 2C, same scale
        for (int z : {0,2}) {
            int sign=(z==0 ? 1 : -1), l=j[z], r=j[z+1];
            auto [A,B]=coefficients(X.times(-sign),e[l],e[r]);
            m[l]+=A.hi;
            m[r]+=B.hi;
            Vec start=p[l]+e[l].times(f[z],G);
            Vec end=p[r]+e[r].times(f[z+1],G);
            Form diff=det(end-start-X.times(1,2),e[r]);
            N mid=(B.lo+B.hi)/2;
            excess.add(det(X,start),sign*P).add(diff,mid);
            excess.err+=(B.hi-mid)*(mag(diff.c)+diff.radius());
            N low=det(X,e[r]).range().lo;
            twiceC+=min(low*B.lo,low*B.hi);
        }
        N price=up(max(N(0),4*P*U*D.range().hi-twiceC),2*W);
        require(price<=128*P);
        Columns q{};
        N cost=price ? ray(-e[i],k,a,b,mode,q) : 0;
        m[i]+=price;
        for (int j=0; j<n; ++j) m[j]+=up(price*q[j],P);
        N rhs=-excess.range().hi-price*up(cost,P);
        require(rhs>0);
        return rhs/U2;
    }

    void bundle(int count, N budget) const {
        require(count>=1 && count<=12);
        largest_bundle=max(largest_bundle,count);
        Columns sum{};
        N gain=0;
        for (int k=0; k<count; ++k) {
            Columns m{};
            N w;
            N v=read_row(m,w);
            require(mag(v)<=128*P);
            gain+=w*v;
            for (int j=0; j<n; ++j) sum[j]+=w*m[j];
        }
        N cap=0;
        for (N x : sum) cap=max(cap,x);
        require(P*gain > budget*cap);
    }
};

void check(Box box, int n, int depth=0) {
    require(depth<=151);
    depth_seen=max(depth_seen,depth);
    ++nodes;
    int code=byte();
    N budget=restrict_box(box,n);
    if (code==0) {
        require(budget<0);
        ++geometric;
    } else if (code<=7) {
        require(budget>=0);
        ++splits;
        int j=code-1;
        N middle=(box[j].lo+box[j].hi)/2;
        require(box[j].lo<middle && middle<box[j].hi);
        Box other=box;
        box[j].hi=middle;
        other[j].lo=middle;
        check(box,n,depth+1);
        check(other,n,depth+1);
    } else {
        require(budget>=0);
        Polygon(box,n).bundle(code-7,budget);
        ++leaves;
    }
}

int main(int argc, char **argv) {
    require(argc==2);
    int part=-1;
    auto end=argv[1]+std::strlen(argv[1]);
    auto r=std::from_chars(argv[1],end,part);
    require(r.ec==std::errc() && r.ptr==end && 0<=part && part<16);
    check(root(8,part),8);
    check(root(12,part),12);
    require(std::getchar()==EOF && std::feof(stdin) && !std::ferror(stdin));
    require(splits+2==leaves+geometric && nodes==2*splits+2);
    std::printf("PASS part=%d nodes=%lld geometric=%lld bundles=%lld rows=%lld "
                "upper=%lld max_rows=%d depth=%d\n",part,nodes,geometric,
                leaves,tests,upper_tests,largest_bundle,depth_seen);
}

