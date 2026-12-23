// Recheck each local curve actually used by an edition profile.
// The primary header supplies the object being tested. The second evaluator
// below has its own arithmetic, partitions and continuous maximization test.
// Input lines: family fraction eta theta quota mesh_count. All six are integers.
// The driver assembles a sorted union after checking each profile's key set.
#include "prices.hpp"
#include <cassert>
#include <tuple>
#ifdef NDEBUG
#error "This checker needs assertions."
#endif

namespace audit {
using i = int64_t;
using w = __int128_t;
using u = __uint128_t;
constexpr i Q = 819200, one = i(1)<<43, price_unit = i(1)<<27;
constexpr i R = one/price_unit, cells = 32768, dx = one/cells;
constexpr i V = 4800*Q;
i endpoints=0, subintervals=0, interior=0, chords=0, curves=0;

i down(w a, w b) {
    assert(b>0 && a>-(w(1)<<125) && a<(w(1)<<125));
    w z = a>=0 ? a/b : -((-a+b-1)/b);
    assert(z>-(w(1)<<60) && z<(w(1)<<60));
    return i(z);
}
i up(w a, w b) { return -down(-a,b); }
i lo(i a, i b=Q) { return down(w(a)*one,b); }
i hi(i a, i b=Q) { return up(w(a)*one,b); }
i mul(i a,i b) { return down(w(a)*b,one); }
i big(i a,i b) { return up(w(a)*b,one); }
i ratio(i a,i b) { assert(a>=0 && b>0); return up(w(a)*one,b); }

// The algorithm uses the lower exponential approximation in the type-17
// decision. Reproduce its exact floor convention, including the residual.
struct Elementary {
    i exp_lo[3*cells+1]={one},exp_hi[3*cells+1]={one};
    i log_lo[cells]={},log_hi[cells]={};
    static i cubic(i s) {
        i upper=up(w(s)*s,2*one);
        return one-s+down(w(s)*s,2*one)-up(w(upper)*s,3*one);
    }
    static i quadratic(i s) { return one-s+up(w(s)*s,2*one); }
    static i left(i s) { return s+down(w(s)*s,2*one); }
    static i right(i s) {
        assert(0<=s && 5*s<=one);
        return s+ratio(up(w(s)*s,2*one),one-s);
    }
    Elementary() {
        for(i k=0;k<3*cells;++k) {
            exp_lo[k+1]=mul(exp_lo[k],cubic(dx));
            exp_hi[k+1]=big(exp_hi[k],quadratic(dx));
        }
        for(i k=0;k<cells*98/100;++k) {
            log_lo[k+1]=log_lo[k]+left(lo(1,cells-k));
            log_hi[k+1]=log_hi[k]+right(hi(1,cells-k));
        }
    }
    i elo(i x) const {
        assert(0<=x && x<=3*one);
        return mul(exp_lo[x/dx],cubic(x%dx));
    }
    i ehi(i x) const {
        assert(0<=x && x<=3*one);
        return big(exp_hi[x/dx],quadratic(x%dx));
    }
    i loglo(i x) const {
        i k=x/dx;
        assert(x>=0 && k<=cells*98/100);
        return log_lo[k]+left(lo(x%dx,one-k*dx));
    }
    i loghi(i x) const {
        i k=x/dx;
        assert(x>=0 && k<=cells*98/100);
        return log_hi[k]+right(hi(x%dx,one-k*dx));
    }
};
const Elementary math;

// Unsigned 128 by 128 product as two limbs, high first.
pair<u,u> product(u a,u b) {
    const u mask=(u(1)<<64)-1;
    u a0=a&mask, a1=a>>64, b0=b&mask, b1=b>>64;
    u ll=a0*b0, lh=a0*b1, hl=a1*b0;
    u middle=(ll>>64)+(lh&mask)+(hl&mask);
    u upper=a1*b1+(lh>>64)+(hl>>64)+(middle>>64);
    return {upper,(middle<<64)|(ll&mask)};
}

// Verify the majorant directly, without evaluating a square root. Values p,q
// enclose K at the ends. For s=V*w in [l,r] require
// cap >= p+(q-p)(s-l)/(r-l) + A - D*V/s.
// Clearing s(r-l) gives a quadratic. Check both ends and the vertex if needed.
void roof(i cap,i l,i r,i p,i q,i A,i D) {
    assert(l>0 && l<r && 3*r<=4*V && D>=0);
    assert(p>=0 && q>=0 && p<12*one && q<12*one && A>=0 && A<12*one);
    ++subintervals;
    i a=p-q;
    w b=w(cap-A-p)*(r-l)-w(a)*l;
    w c=w(D)*V*(r-l);
    assert(w(cap-A-p)*l+w(D)*V>=0 && w(cap-A-q)*r+w(D)*V>=0);
    if(a>0 && -b>2*w(a)*l && -b<2*w(a)*r) {
        ++interior;
        assert(product(u(4*a),u(c))>=product(u(-b),u(-b)));
    }
}

struct Sweep {
    i b,f,h;
    Sweep(i length,i split,i first):b(length),f(split),h(first) {
        assert(0<=h && h<=f && f<=b && (!b || f>0));
    }
    // Physical-time form. Tlo,Thi enclose the denominator, in dyadic units.
    i at(i used,bool flat,i Tlo=one,i Thi=one) const {
        assert(used>=0 && used<=b && Tlo>0 && Tlo<=Thi);
        if(flat) { assert(used>=f); return ratio(2*hi(b),Tlo); }
        assert(used<=f);
        if(!used) return 0;
        if(f==h) return ratio(2*hi(used),Tlo-hi(f-used));
        i k=max(used,h);
        i a0=Tlo-hi(k),a1=Tlo-hi(k-used),a2=Tlo-hi(f),a3=Tlo-hi(f-used);
        assert(min(min(a0,a1),min(a2,a3))>0);
        i num=hi(used);
        i first=ratio(big(max(i(0),Thi-lo(b)),num),mul(a0,a1));
        i last=ratio(big(hi(b-f),num),mul(a2,a3));
        i part=ratio(big(hi(f-k),num),mul(a0,a3));
        return 2*(first+math.loghi(part)+last);
    }
    // Direct charge for types 2 and 3. Use four separate logarithms here.
    i fixed(i used,bool flat) const {
        if(flat) {assert(used>=f); return 2*hi(b);}
        assert(used>=0 && used<=f);
        if(h==f) return ratio(2*hi(used),one-hi(f)+lo(used));
        i k=max(h,used);
        i first=ratio(big(one-lo(b),hi(used)),mul(one-hi(k),one-hi(k-used)));
        i last=ratio(big(hi(b-f),hi(used)),mul(one-hi(f),one-hi(f-used)));
        i mid=math.loghi(hi(f))+math.loghi(hi(k-used))
             -math.loglo(lo(k))-math.loglo(lo(f-used));
        return 2*max(i(0),first+mid+last);
    }
};

// An audit does not assume the producer's breakpoints or its choice of segment
// count. It checks coverage, required knots, and the actual squared mesh error.
struct Audit {
    const Curve& source;
    size_t pos=0;
    i cur=0;
    i nsegs;
    template<class Check>
    void piece(i end,i radius,bool constant,Check test_point) {
        if(cur==end)return;
        assert(cur<end && end<=Q && radius>0 && radius<=Q);
        const i start=cur;
        i count=constant?1:up(w(end-start)*nsegs,radius);
        for(i j=1;j<=count;j++) {
            assert(pos<source.line.size());
            auto s=source.line[pos++];
            i next=start+(end-start)*j/count, len=next-cur;
            assert(next==s.end && len>0 && s.upper0>=s.upper1 && s.upper0<12*price_unit);
            i lift=up(w(6)*price_unit*len*len,w(radius)*radius);
            assert(s.upper1>=lift);
            test_point(cur,(s.upper0-lift)*R);
            test_point(next,(s.upper1-lift)*R);
            cur=next;
            ++chords;endpoints+=2;
        }
    }
    // Flat/convex pieces use no lift and unit mesh scale Q.
    template<class Check>
    void convex(i end,bool constant,Check test_point) {
        if(cur==end)return;
        assert(cur<end && end<=Q);
        i start=cur, count=constant?1:up(w(end-cur)*nsegs,Q);
        for(i j=1;j<=count;j++) {
            assert(pos<source.line.size());
            auto s=source.line[pos++];
            i next=start+(end-start)*j/count;
            assert(next==s.end && cur<next && 0<=s.upper1 && s.upper1<=s.upper0 && s.upper0<12*price_unit);
            test_point(cur,s.upper0*R);
            test_point(next,s.upper1*R);
            cur=next;
            ++chords;endpoints+=2;
        }
    }
    void credits(i guarantee,i premium) {
        assert(guarantee>=source.gain*R && premium<=source.excess*R);
        assert(-price_unit<=source.gain && source.gain<=2*price_unit);
        assert(0<=source.excess && source.excess<=2*price_unit);
    }
    void ordinary(i family,i a,i b) {
        i arg=hi(3*a,4*Q);
        i c=big(one-lo(b),one-math.elo(arg));
        i g=lo(b)+mul(lo(2,3),mul(one-hi(b),one-math.ehi(mul(lo(3,4),lo(a)))));
        credits(g,0);
        i f=family==2 ? 2*b*Q/(2*Q+b) : min(Q/2,b);
        i h=family==2 ? f : min(f,max(i(0),(2*b-Q)*5/4));
        Sweep S(b,f,h);
        assert((h==f && 3*f<=2*Q) || (2*f<=Q && 10*b<=7*Q));
        convex(b-f,true,[&](i z,i cap){ assert(cap>=c+S.fixed(b-z,true)); });
        auto check=[&](i z,i cap){ assert(cap>=c+S.fixed(b-z,false)); };
        piece(b-h,Q,false,check);
        piece(b,Q,false,check);
        convex(b+a,false,[&](i z,i cap){
            assert(cap>=big(one-lo(b),max(i(0),math.ehi(lo(3*(z-b),4*Q))-math.elo(arg))));
        });
    }
    void walking(i a,i b,int eta,int theta) {
        i ul=mul(lo(3*theta,400),lo(a)),uh=big(hi(3*theta,400),hi(a));
        i vl=mul(mul(lo(eta,100),lo(b)),lo(b)+lo(1,10));
        i vh=big(big(hi(eta,100),hi(b)),hi(b)+hi(1,10));
        i z=math.ehi(vl),p=math.ehi(vl+ul),s=up(z+2*p,3);
        i g=lo(b)+lo(a)/2-one+down(w(math.elo(vh))*(one+vl),3*one)
            +down(w(2)*math.elo(vh+uh)*(one+ul+vl),3*one);
        credits(g,0);
        i base=big(p,math.loghi(hi(3*a,4*Q)));
        convex(b,false,[&](i x,i cap){
            i late=math.loghi(ratio(hi(b-x),one-hi(a,2*Q)));
            assert(cap>=base+big(2*s,late));
        });
        convex(a+b,false,[&](i x,i cap){
            assert(cap>=big(p,math.loghi(hi(3*(a+b-x),4*Q))));
        });
    }
    void restart(int family,i a,i b,int eta,int theta,const Prices& posted) {
        i t=a+b, minw=min(Q*100,b*eta)*48, maxw=family==19?4*V/3:V;
        assert(0<=minw && minw<=V && minw<=maxw);
        i front_lo=0,front_hi=0,Z=0, theta_hi=one, premium=0;
        i discount=one-lo(minw,maxw);
        if(family==13) {
            front_lo=lo(a); front_hi=hi(a);
            Z=2*a/3;
            premium=big(discount,one-lo(a));
        } else if(family==17) {
            i pl=mul(lo(3*theta,400),lo(a)), ph=big(hi(3*theta,400),hi(a));
            i el=math.elo(ph); theta_hi=math.ehi(pl);
            i W=lo(a)/2-big(hi(2,3),max(i(0),one-mul(el,one+pl)));
            Z=down(w(W)*Q,one);
            front_lo=mul(el,math.loglo(lo(3*a,4*Q)));
            front_hi=big(theta_hi,math.loghi(hi(3*a,4*Q)));
        } else {
            assert(family==19);
            Z=a; front_lo=2*lo(a); front_hi=2*hi(a);
            premium=big(front_hi,hi(minw,maxw));
        }
        i lost=mul(front_lo,lo(minw,V));
        credits(lo(b)+mul(one-hi(minw,V),lo(Z)),premium);
        i unit=Q-Z, f=min(b,unit/2);
        i h=(10*b>=7*unit)?f:min(f,max(i(0),5*(2*b-unit)/4));
        assert(0<=Z && Z<=a && unit>=b && 10*unit>=Q && f>0);
        assert(2*f<=unit && (h==f || 10*b<7*unit));
        assert(Z==posted.zstart && posted.f==f && posted.h==h);
        Sweep late(b,f,h);
        auto bound=[&](i x,i cap,bool flat) {
            // Check the term with no first-sweep loss separately.
            i raw=late.at(b-x,flat,lo(unit),hi(unit));
            assert(cap>=raw);
            if(!minw){assert(cap>=raw+front_hi);return;}
            if(minw==maxw)return;
            assert((maxw-minw)%16==0);
            i l=minw;
            auto ordinate=[&](i w0) {
                // Enclose T directly as a rational, with fixed physical knots.
                i n=unit*V+Z*w0;
                return late.at(b-x,flat,lo(n,Q*V),hi(n,Q*V));
            };
            i p=ordinate(l);
            for(int j=1;j<=16;j++){
                i r=minw+(maxw-minw)*j/16,q=ordinate(r);
                roof(cap,l,r,p,q,front_hi,lost);
                p=q;l=r;
            }
        };
        convex(b-f,true,[&](i x,i cap){bound(x,cap,true);});
        auto inner=[&](i x,i cap){bound(x,cap,false);};
        piece(b-h,unit,false,inner);
        piece(b,unit,false,inner);
        if(family==13) {
            convex(t,true,[&](i,i cap){assert(cap>=big(discount,hi(a)));});
        } else if(family==17) {
            convex(t,false,[&](i x,i cap) {
                assert(cap>=big(big(discount,theta_hi),math.loghi(hi(3*(t-x),4*Q))));
            });
        } else {
            i af=min(a,Q/2), ah=min(af,max(i(0),(2*a-Q)*5/4));
            assert(2*af<=Q && (af==ah || 10*a<7*Q));
            Sweep early(a,af,ah);
            convex(t-af,true,[&](i x,i cap){assert(cap>=big(discount,early.at(t-x,true)));});
            auto first=[&](i x,i cap){assert(cap>=big(discount,early.at(t-x,false)));};
            piece(t-ah,Q,false,first);
            piece(t,Q,false,first);
        }
    }
};
void run(int family,int fraction,int eta,int theta,int quota,int precision) {
    assert(family==2 || family==3 || family==4 || family==13 || family==17 || family==19);
    assert(0<quota && quota<=8192 && (precision==160 || precision==180));
    assert(0<=fraction && fraction<=1000 && fraction%50==0 && 0<=eta && eta<=150);
    assert(0<=theta && theta<=120 && (family!=4 || fraction<=900));
    if(family>4)assert(100<=fraction && fraction<=900 && eta<=140 && theta<=(family==17?100:0));
    static const Unary producer;
    Curve report;
    Prices posted{producer,precision};
    posted.make(report,quota,Code{family,fraction,eta,theta});
    i t=100*quota,b=t*fraction/1000,a=t-b;
    assert(t*fraction==1000*b && report.built && posted.a==a && posted.b==b);
    Audit check{report,0,0,precision};
    if(family<=3)check.ordinary(family,a,b);
    else if(family==4)check.walking(a,b,eta,theta);
    else check.restart(family,a,b,eta,theta,posted);
    assert(check.cur==t && check.pos==report.line.size());
    ++curves;
}
} // namespace audit

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    array<int,6> key{},last{};
    while(cin>>ws && cin.peek()!=EOF){
        for(auto& x:key)assert(cin>>x);
        assert(last<key);
        apply(audit::run,key);
        last=key;
    }
    assert(cin.eof() && audit::curves>0);
    cout<<"curves "<<audit::curves<<" chords "<<audit::chords
        <<" endpoints "<<audit::endpoints<<" intervals "<<audit::subintervals
        <<" interior_vertices "<<audit::interior<<"\n";
}
