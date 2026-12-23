// Outward rational enclosures for the normalized local prices.
// Every exponent, logarithm, temporal fraction and interpolation is evaluated without floating point.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <memory>
#include <string>
#include <iostream>
#include <fstream>
using namespace std;
using I=int64_t;
using B=__int128_t;
#define test(z) do{if(!(z)){cerr<<__FILE__<<" line "<<__LINE__<<" failed: "<<#z<<"\n";abort();}}while(0)
constexpr I FW=I(1)<<43,POINT=I(1)<<27,UNIT=819200,WORK=8192,SU=UNIT/WORK;
constexpr I COUNT=10000000,PROB=1000000000,PRICE=1000000000;
constexpr I LUNIT=100000000,TIME=3200000000000LL,SB=TIME/LUNIT;
static_assert(TIME%LUNIT==0&&SB%1000==0&&FW%POINT==0);
inline I ceiling(B x,I d){test(x>=0&&d>0);B c=(x+d-1)/d;test(c<=(B(1)<<62));return I(c);}
inline I floorDiv(B x,B d){
 test(d>0);B t=x<0?-((-x+d-1)/d):x/d;test(t>-(B(1)<<62)&&t<(B(1)<<62));return I(t);
}
inline I ceilDiv(B x,B d){return -floorDiv(-x,d);}
struct Intv{
 I l,h;
 Intv():l(0),h(0){}
 explicit Intv(I x):l(x),h(x){}
 Intv(I a,I b):l(a),h(b){test(a<=b&&a>-(I(1)<<57)&&b<(I(1)<<57));}
};
inline Intv num(I n,I d=1){
 return {floorDiv(B(FW)*n,d),ceilDiv(B(FW)*n,d)};
}
inline Intv operator+(Intv a,Intv b){return{a.l+b.l,a.h+b.h};}
inline Intv operator-(Intv a,Intv b){return{a.l-b.h,a.h-b.l};}
inline Intv operator*(Intv a,Intv b){
 test(a.l>=0&&b.l>=0);
 return {I((B(a.l)*b.l)>>43),I((B(a.h)*b.h+FW-1)>>43)};
}
inline Intv operator/(Intv a,Intv b){
 test(a.l>=0&&b.l>0);return{I(B(FW)*a.l/b.h),ceiling(B(FW)*a.h,b.l)};
}
inline Intv positive(Intv a){return {max(I(0),a.l),max(I(0),a.h)};}
constexpr int QEXP=32768;
constexpr I JUMP=FW/QEXP;
const Intv ONE(FW);
struct Unary{
 array<Intv,3*QEXP+1> E;
 array<Intv,QEXP> L;
 inline Intv grow(Intv u)const{
    test(u.l>=0&&u.h<=FW/5);
    auto r=u*u/num(2);
    return {u.l+r.l,u.h+(r/(ONE-u)).h};
 }
 inline Intv power(Intv u)const{
    test(u.l>=0&&u.h<=JUMP);
    auto r=u*u/num(2);auto v=ONE-u+r;
    return {v.l-(r*u/num(3)).h,v.h};
 }
 Unary(){
    E[0]=ONE;
    Intv step=power(Intv(JUMP));
    for(int j=1;j<=3*QEXP;j++)E[j]=E[j-1]*step;
    for(int j=1;j<=QEXP*98/100;j++)
       L[j]=L[j-1]+grow(num(1,QEXP-j+1));
 }
 Intv atLog(I t)const{
    if(t<=0)return Intv(0);
    I k=t/JUMP;test(k<=QEXP*98/100);
    return L[k]+grow(num(t-k*JUMP,FW-k*JUMP));
 }
 Intv atExp(I t)const{
    test(t>=0&&t<=3*FW);
    I k=t/JUMP;
    return E[k]*power(Intv(t-k*JUMP));
 }
 Intv logc(Intv x)const{test(x.l>=0);return{atLog(x.l).l,atLog(x.h).h};}
 Intv expc(Intv x)const{return{atExp(x.h).l,atExp(x.l).h};}
};
struct Code{int family,fraction,eta,theta;};
struct Segment{
 int end,upper0,upper1;
};
struct Curve{
 bool built=false;
 I gain=0,excess=0;
 vector<Segment> line;
};
struct Prices{
 const Unary& lib;
 int slices;
 I total,b,a,f,h;
 Intv q,pre,F,H,mu,logbase,slope,theta;
 int family;
 // All physical quantities a,b,f,h,zstart are integers in [0,UNIT].
 // The scalar t=1-k is represented with denominator VERT; kZ is the credit
 // guaranteed by the first visit before the late fraction is computed.
 static constexpr I KNOTS=16;
 static constexpr I VERT=3*UNIT*100*KNOTS;
 I zstart=0,af=0,ah=0,lower=0,upper=0,mesh=0;
 Intv frontbase,frontmult,abar,charge,loss;
 array<I,KNOTS+1> knot;
 array<Intv,KNOTS+1> scales;
 static I iroot(B v){
    test(v>=0);
    if(!v)return 0;
    unsigned long long hi=v>>64,lo=v;
    int bits=(hi?128-__builtin_clzll(hi):64-__builtin_clzll(lo));
    test(bits<=124);I x=I(1)<<((bits+1)/2);
    for(;;){
       I y=I((x+v/x)/2);
       if(y>=x)break;
       x=y;
    }
    test(B(x)*x<=v&&B(x+1)*(x+1)>v);
    return x;
 }
 Intv core(Intv T,I B0,I F0,I H0,I u0,bool plateau)const{
    // Holds at either one-sided endpoint. Time, not fraction, is fixed.
    test(F0<=B0&&H0<=F0&&u0>=0&&u0<=B0);
    auto f=num(F0,UNIT),u=num(u0,UNIT),b=num(B0,UNIT);
    if(plateau)return num(2)*b/T;
    test(u0<=F0);
    if(u0==0)return Intv(0);
    if(F0==H0)return num(2)*u/(T-num(F0-u0,UNIT));
    I k0=max(H0,u0);
    auto k=num(k0,UNIT),ku=num(k0-u0,UNIT),fu=num(F0-u0,UNIT);
    auto start=positive(T-b)*u/((T-k)*(T-ku));
    auto stop=num(B0-F0,UNIT)*u/((T-f)*(T-fu));
    // log((T-k)(T-f+u)/[(T-f)(T-k+u)])= -log(1-(F-k)u/[(T-k)(T-F+u)])
    auto mid=lib.logc(num(F0-k0,UNIT)*u/((T-k)*(T-fu)));
    return num(2)*positive(start+mid+stop);
 }
 I step_max(I left,I right,I p,I q)const{
    // Upper chord for the convex conditional price and the exact concave offset.
    I d=loss.l;
    test(right>left&&left>0&&d>=0);
    if(p<=q)return q+abar.h-I(B(d)*VERT/right);
    I m=floorDiv(B(p-q)*VERT,right-left);
    test(m>=0&&m<(I(1)<<58));
    B D=B(d)*VERT*VERT;
    if(B(m)*left*left>=D)
       return p+abar.h-I(B(d)*VERT/left);
    if(B(m)*right*right<=D)
       return p+abar.h-I(B(m)*(right-left)/VERT)-I(B(d)*VERT/right);
    return p+abar.h+ceiling(B(m)*left,VERT)-2*iroot(B(m)*d);
 }
 Intv rate(int stripe,I z)const{
    if(stripe==4||stripe==5){
       test(b<=z&&z<=total);
       if(family==13)return frontbase*frontmult;
       if(family==17)return frontmult*theta*lib.logc(num(3*(total-z),4*UNIT));
       test(family==19);
       return frontmult*core(ONE,a,af,ah,total-z,stripe==5);
    }
    I u=b-z;
    I p=core(ONE-num(zstart,UNIT),b,f,h,u,stripe==1).h;
    if(!lower)return Intv(p+abar.h);
    if(lower>=upper)return Intv(p);
    I q=core(scales[0],b,f,h,u,stripe==1).h;
    for(I i=0;i<KNOTS;i++){
       I r=core(scales[i+1],b,f,h,u,stripe==1).h;
       p=max(p,step_max(knot[i],knot[i+1],q,r));
       q=r;
    }
    return Intv(p);
 }
 void finish(Curve&curve,Code code){
    test(family==13||family==17||family==19);
    test(code.fraction>=100&&code.fraction<=900);
    test(code.eta>=0&&code.eta<=140);
    I raw=min(B(UNIT)*100,B(code.eta)*b);
    lower=raw*(VERT/(UNIT*100));
    upper=family==19?4*VERT/3:VERT;
    test(lower<=VERT&&lower<=upper);
    auto half=num(1,2);
    auto credit=ONE-num(lower,VERT);
    charge=Intv(0);
    frontmult=ONE-num(lower,upper);
    if(family==13){
        zstart=2*a/3;
        charge=frontmult*(ONE-pre);
        frontbase=abar=pre;
    }else if(family==17){
        test(code.theta>=0&&code.theta<=100);
        auto u=num(3*code.theta,400)*pre;theta=lib.expc(u);
        auto G=pre*half-num(2,3)*positive(ONE-theta*(ONE+u));
        zstart=floorDiv(B(G.l)*UNIT,FW);
        abar=theta*lib.logc(num(3*a,4*UNIT));
    }else{
        zstart=a;
        af=min(UNIT/2,a);
        ah=clamp((a-UNIT/2)*5/2,I(0),af);
        abar=num(2)*pre;
        charge=abar*(ONE-frontmult);
    }
    test(zstart>=0&&zstart<=a);
    I rc=UNIT-zstart;
    mesh=rc;test(rc>=UNIT/10&&rc>=b);
    f=min(b,rc/2);h=clamp((2*b-rc)*5/4,I(0),f);
    if(10*b>=7*rc)h=f;
    test(h<=f&&2*f<=rc&&(h==f||10*b<=7*rc));
    loss=abar*num(lower,VERT);
    for(I j=0;j<=KNOTS;j++){
        test(j*(upper-lower)%KNOTS==0);
        knot[j]=lower+j*(upper-lower)/KNOTS;
        scales[j]=ONE-num(zstart,UNIT)+num(zstart,UNIT)*num(knot[j],VERT);
    }
    auto gain=q+credit*num(zstart,UNIT);
    curve.gain=floorDiv(gain.l,FW/POINT);
    curve.excess=ceiling(max(I(0),charge.h),FW/POINT);
    test(curve.excess<=2*POINT);
    add(curve,1,0,b-f,true,true);
    add(curve,2,b-f,b-h,false);
    add(curve,3,b-h,b,false);
    mesh=UNIT;
    if(family==19){
        add(curve,5,b,total-af,true,true);
        add(curve,4,total-af,total-ah,false);
        add(curve,4,total-ah,total,false);
    }else add(curve,4,b,total,true,family==13);
    test(!curve.line.empty()&&curve.line.back().end==total);
 }

 Intv value(int region,I z)const{
    if(family>4)return rate(region,z);
    if(family==4){
       if(region==1){
          auto u=num(b-z,UNIT);
          return logbase+num(2)*slope*lib.logc(u/(ONE-pre/num(2)));
       }
       test(region==2);
       return theta*lib.logc(num(3*(total-z),4*UNIT));
    }
    if(region==4)return (ONE-q)*positive(lib.expc(num(3*(z-b),4*UNIT))-mu);
    if(region==1)return logbase+num(2)*q;
    auto u=num(b-z,UNIT);
    test(z<=b&&z>=b-f);
    if(h==f)return logbase+num(2)*u/(ONE-F+u);
    I k=region==2?b-z:h;
    test(k<=f&&k>=b-z);
    Intv A=num(k,UNIT);
    auto first=(ONE-q)*u/((ONE-A)*(ONE-num(k-b+z,UNIT)));
    auto last=num(b-f,UNIT)*u/((ONE-F)*(ONE-num(f-b+z,UNIT)));
    auto mid=lib.logc(F)+lib.logc(num(k-b+z,UNIT))-lib.logc(A)-lib.logc(num(f-b+z,UNIT));
    return logbase+num(2)*positive(first+mid+last);
 }
 I rounded(Intv v)const{
    I r=ceiling(max(I(0),v.h),FW/POINT);test(r>=0&&r<12*POINT);return r;
 }
 void add(Curve&curve,int id,I left,I right,bool convex,bool flat=false)const{
    if(left>=right)return;
    test((curve.line.empty()?0:curve.line.back().end)==left);
    I n=flat?1:ceiling((right-left)*slices,mesh);
    I z=left,start=rounded(value(id,z));
    for(I j=1;j<=n;j++){
       I t=left+(right-left)*j/n;
       I end=rounded(value(id,t));
       // Lower bound -48 on the second derivative. Add 48/8 times the squared mesh.
       I bonus=convex?0:ceiling(B(6)*POINT*(t-z)*(t-z),mesh*mesh);
       test(t>z&&t<=UNIT&&max(start,end)+bonus<12*POINT);
       curve.line.push_back({int(t),int(max(start,end)+bonus),int(end+bonus)});
       z=t;start=end;
    }
 }
 void make(Curve&curve,I w,Code code){
    test(w>=0&&w<=WORK&&!curve.built);
    total=w*SU;family=code.family;
    test(code.fraction>=0&&code.fraction<=1000&&code.fraction%10==0);
    test(total*code.fraction%1000==0);
    test((family==2||family==3||family==4||family==13||family==17||family==19));
    b=total*code.fraction/1000;a=total-b;
    q=num(b,UNIT);pre=num(a,UNIT);
    curve.built=true;
    if(w==0)return;
    if(family>4){finish(curve,code);return;}
    mesh=UNIT;
    Intv g;
    if(family==4){
       test(code.fraction<=900&&code.eta>=0&&code.eta<=150&&code.theta>=0&&code.theta<=120);
       Intv u=num(3*code.theta,400)*pre;
       Intv v=num(code.eta,100)*q*(q+num(1,10));
       auto z=lib.expc(v);
       theta=lib.expc(v+u);slope=(z+num(2)*theta)/num(3);
       g=q+pre/num(2)-ONE+z*(ONE+v)/num(3)+num(2)*theta*(ONE+u+v)/num(3);
       logbase=theta*lib.logc(num(3,4)*pre);
       add(curve,1,0,b,true);
       add(curve,2,b,total,true);
    }else{
       mu=lib.expc(num(3,4)*pre);
       logbase=(ONE-q)*positive(ONE-mu);
       g=q+num(2,3)*logbase;
       f=family==2?2*b*UNIT/(2*UNIT+b):min(UNIT/2,b);
       h=family==2?f:clamp((b-UNIT/2)*5/2,I(0),f);
       test(0<=h&&h<=f&&f<=b&&f<UNIT);
       if(h!=f)test(f<=UNIT/2&&10*b<=7*UNIT);
       if(b==UNIT)test(h==f);
       F=num(f,UNIT);H=num(h,UNIT);
       add(curve,1,0,b-f,true,true);
       add(curve,2,b-f,b-h,false);
       add(curve,3,b-h,b,false);
       add(curve,4,b,total,true);
    }
    curve.gain=floorDiv(g.l,FW/POINT);
    test(curve.gain>=-POINT&&curve.gain<=2*POINT&&curve.line.back().end==total);
 }
};

