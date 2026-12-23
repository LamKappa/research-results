#include "prices.hpp"
#include <ctime>
#include <limits>
using Ind=pair<int,int>;
using Menu=vector<Ind>;
struct Band{I beta,start,end,weight;};
struct Knot{I length;vector<Menu> offers;};
struct Input{
 I lo,hi,z,D,e,inner,outer,angles,n,segments,m;
 I P0,P1;
 vector<Code> ops;vector<Band> bands;vector<Knot> table;
 void read(const string&name){
    ifstream in(name);test(in.good());
    int version,j,k,t;
    test(in>>version&&version==16401);
    test(in>>lo>>hi>>z>>D>>e>>inner>>outer>>angles>>n>>segments>>m);
    test(lo>=0&&lo<=hi&&hi<=1000000&&z>0&&z<=1000&&D>=50&&D<=100000&&e>0&&e<=1000000&&e>=D);
    test(inner>=1&&inner<=200&&outer>=1&&outer<=400);
    test(n>=40&&n<=20000&&angles>=500&&angles<=40000&&TIME%n==0&&TIME%angles==0&&segments>=5&&segments<=1000);
    test(m>=10&&m<=500&&n%m==0);
    P0=(lo+1500*z)*(TIME/1000000);
    P1=ceiling(B(hi+1500*z)*10*(D+1),D)*(TIME/10000000);
    test(P0>=TIME/2&&P1>=P0&&P1<=3*TIME);
    test(in>>j>>k>>t);test(j>=1&&j<=3000&&k>=0&&k<=2500&&t>=2&&t<40000);
    ops.resize(j);bands.resize(k);table.resize(t);
    for(auto&c:ops){
       test(in>>c.family>>c.fraction>>c.eta>>c.theta);
       test(((2<=c.family&&c.family<=4)||c.family==13||c.family==17||c.family==19)&&c.fraction>=0&&c.fraction<=(c.family==4?900:1000)&&c.fraction%50==0);
       if(c.family>4){
           test(c.fraction>=100&&c.fraction<=900&&c.eta>=0&&c.eta<=140&&c.theta>=0&&c.theta<=100);
           if(c.family!=17)test(c.theta==0);
       }
       test(c.eta>=0&&c.eta<=150&&c.theta>=0&&c.theta<=120);
    }
    I sum=0;
    for(auto&b:bands){
       test(in>>b.beta>>b.start>>b.end>>b.weight);
       test(b.beta>0&&b.beta<=b.start&&b.start<b.end&&b.end<=m&&b.weight>0&&b.weight<=PROB);
       test(b.beta*100<=89*m&&b.beta*2000<3*z*m);
       sum+=b.weight;
    }
    test(sum<=PROB);
    I last=0;
    for(auto&r:table){
       test(in>>r.length&&r.length>last&&r.length<=3*LUNIT/2);last=r.length;
       r.offers.resize(inner+outer);
       for(auto&row:r.offers){
           int sz;test(in>>sz&&sz>=0&&sz<=j);
           row.resize(sz);I total=0,pos=-1;
           for(auto&it:row){
             test(in>>it.first>>it.second&&it.first>pos&&it.first<j&&it.second>0&&it.second<=COUNT);
             pos=it.first;total+=it.second;
           }
           test(total<=COUNT);
       }
    }
    test(table.front().length==e&&table.back().length==3*LUNIT/2);
    in>>ws;test(in.eof());
 }
 vector<Menu> bills;
 int idx=1;
 void combine(I v){
    while(v>table[idx].length){++idx;test(idx<(int)table.size());}
    const auto&t=table[idx];const auto&r=table[idx-1];
    I p=t.length-v,q=v-r.length;
    test(min(p,q)>=0&&p+q>0);
    bills.resize(inner+outer);
    for(int z=0;z<inner+outer;z++){
        const auto&a=r.offers[z];const auto&b=t.offers[z];
        size_t i=0,j=0;auto&out=bills[z];out.clear();I total=0;
        while(i<a.size()||j<b.size()){
           int k=min(i==a.size()?100000:a[i].first,j==b.size()?100000:b[j].first);I value=0;
           if(i<a.size()&&a[i].first==k)value+=p*a[i++].second;
           if(j<b.size()&&b[j].first==k)value+=q*b[j++].second;
           value/=p+q;
           if(value){out.push_back({k,int(value)});total+=value;}
        }
        test(total<=COUNT);
    }
 }
};
struct Interval{I start,end,cum,limit;};
struct Timing{
 I length,quota,step,unit;
 Interval s[6];int cnt;
 void set(const Input&v,I l,I M,I low,I high,bool left){
    cnt=0;length=l;unit=TIME/v.n;step=unit*UNIT;
    I cumulative=0;
    for(I j=0;;j++){
       I right=(left&&!j?low:high)+j*v.P1;
       I a=max(I(0),right-M),b=min(TIME,right);
       if(a>=TIME)break;
       if(b>a){
          test(cnt<6&&a>=cumulative);
          if(cnt)test(a>=s[cnt-1].end);
          s[cnt++]={a,b,cumulative,b/unit};
          cumulative+=b-a;
       }
    }
    quota=min(WORK,cumulative*WORK/l);
 }
};
I ecalls=0,evals=0,blocks=0,curves=0;
struct Sum{
 I n;
 vector<B> ag,dg;
 B gross,surcharge;
 void clear(I size){
    surcharge=0;n=size;ag.assign(n+1,0);dg.assign(n+1,0);gross=0;
 }
 inline void add(const Timing&t,const Curve&f,I wt){
    gross+=B(f.gain)*wt;surcharge+=B(f.excess)*wt;
    // Walk through the time grid once, jumping to the end of each affine piece or held interval.
    int k=0;size_t id=0;
    I point=0,prev=0;
    I final=t.quota*SU*t.length;
    while(point<n&&k<t.cnt){
       I v=point*t.unit;
       auto&slot=t.s[k];
       if(v>=slot.end){k++;continue;}
       bool active=v>=slot.start;
       I Z=(slot.cum+(active?v-slot.start:0))*UNIT;
       if(Z>=final)break;
       while(I(f.line[id].end)*t.length<Z){
          prev=I(f.line[id].end)*t.length;
          id++;
          test(id<f.line.size());
       }
       const auto&p=f.line[id];
       I right=I(p.end)*t.length;
       I q=active?min(slot.limit,point+(right-Z)/t.step):slot.start/t.unit;
       q=min(n-1,q);test(point<=q&&prev<=Z&&Z<=right&&prev<right);
       // q may equal an interval endpoint, including the last point of an affine cell.
       I dy=I(p.upper0)-p.upper1;
       I u=p.upper0,j=0;
       if(dy){
          u-=I((B(dy)*(Z-prev))/(right-prev));
          if(active&&q>point)j=I((B(dy)*t.step)/(right-prev));
       }
       B y=B(u+point*j)*wt;
       ag[point]+=y;
       ag[q+1]-=y;
       if(j){
          B d=B(j)*wt;
          dg[point]+=d;dg[q+1]-=d;
       }
       point=q+1;
       blocks++;
    }
 }
};
struct Proof{
 Input input;
 Sum sum;
 vector<vector<unique_ptr<Curve>>> cache;
 I reps=0;
 const Unary& lib;
 I excessPeak=0;
 I minimum=100*PRICE,maximum=0,at_min=0;
 vector<I> height[2],extra[2];I slack[2]={},income[2]={};
 void start(){
     auto&u=input;
     cache.resize(u.ops.size());for(auto&x:cache)x.resize(WORK+1);
     for(int c=0;c<2;c++){
        height[c].assign(u.n,-100*PRICE);
        I L=0;
        for(auto&b:u.bands){
           I y=c?u.hi:u.lo;
           L+=b.weight*b.beta;
           I d=b.end-b.start;
           if(d>1){
              // Extra debit from excess internal length. Single-bin bands always use length only.
              slack[c]+=min(ceiling(B(PRICE)*y*3*u.z*b.weight,4LL*1000000*1000*PROB),ceiling(B(PRICE)*y*b.beta*b.weight,2LL*1000000*d*PROB));
           }
        }
        income[c]=floorDiv(B(PRICE)*L*(c?u.hi:u.lo),B(2)*1000000*u.m*PROB);
     }
 }
 Curve& price(int id,I quota){
    auto&pt=cache[id][quota];
    if(!pt){pt=make_unique<Curve>();Prices A{lib,int(input.segments)};A.make(*pt,quota,input.ops[id]);curves++;}
    return *pt;
 }
 void run(I r){
    auto&u=input;I ell=r*SB,width=ell*u.z/1000;
    test(ell*u.z%1000==0);
    u.combine(r);sum.clear(u.n);
    I resolution=TIME/u.angles;
    Timing t;
    I consumed=0;
    for(int row=r==u.e?u.inner:0;row<u.inner+u.outer;row++){
       bool side=row<u.inner;
       I j=row-u.inner;
       I l=side?width*row/u.inner:width+j*TIME/u.outer;
       I h=side?width*(row+1)/u.inner:min(u.P0,width+(j+1)*TIME/u.outer);
       if(l>=h||u.bills[row].empty())continue;
       for(I a=l;a<h;a+=resolution){
          I b=min(a+resolution,h);
          t.set(u,ell,width,a,b,side);
          if(!t.quota)continue;
          ecalls++;
          I amount=0;
          for(auto [id,w]:u.bills[row]){
              amount+=w;
              Curve&f=price(id,t.quota);
              sum.add(t,f,w*(b-a));
              evals++;
          }
          test(amount<=COUNT);
       }
       consumed+=h-l;
    }
    test(consumed<=u.P0);
    static_assert((B(TIME)*COUNT*POINT)%(10*PRICE)==0);
    constexpr B reduction=B(TIME)*COUNT*POINT/(10*PRICE);
    // The raw aggregate may be above 128 bits if multiplied by num first.
    // Directed 10^-10 per integral, followed by the common dilation.
    I gross=floorDiv(sum.gross,reduction);
    gross=floorDiv(B(gross)*u.D,10*(u.D+1));
    I premium=ceilDiv(sum.surcharge,reduction);
    premium=ceilDiv(B(premium)*u.D,B(10)*(u.D+1));
    excessPeak=max(excessPeak,3*gross+2*premium);
    if(gross<minimum)minimum=gross,at_min=r;
    maximum=max(maximum,gross);
    I L=r==u.e?0:r*u.D,V=LUNIT*(u.D+1);
    for(int c=0;c<2;c++){
        I x=c?u.hi:u.lo;
        extra[c].assign(u.m+1,0);
        for(auto&b:u.bands){
            I d=b.end-b.start;
            B e=B(2)*b.beta*V*1000-B(2)*u.z*u.m*L;
            if(d>1)e=min(e,B(2)*b.beta*V*1000-B(3)*u.z*d*V);
            if(e<=0)continue;
            I z=ceilDiv(B(x)*b.weight*e,B(4)*d*V*1000*1000000);
            extra[c][b.start]+=z;extra[c][b.end]-=z;
        }
        for(int j=1;j<u.m;j++)extra[c][j]+=extra[c][j-1];
    }
    B A=0,D=0;
    for(int j=0;j<u.n;j++){
       A+=sum.ag[j];D+=sum.dg[j];
       B raw=A-j*D;
       test(raw>=0&&raw<=B(TIME)*POINT*COUNT*40);
       I cost=ceilDiv(raw,reduction);
       cost=ceilDiv(B(cost)*u.D,10*(u.D+1));
       for(int c=0;c<2;c++){
          I value=2*(cost+extra[c][j/(u.n/u.m)])-3*gross;
          height[c][j]=max(height[c][j],value);
       }
    }
    reps++;
 }
 void output(){
    auto&u=input;
    cout<<"PROFILE "<<u.lo<<" "<<u.hi<<" "<<u.z<<" "<<u.D<<" "<<u.e<<" "<<u.n<<" "<<u.m<<"\n";
    cout<<"CASH "<<minimum<<" "<<maximum<<" "<<at_min<<" "<<excessPeak<<"\n";
    cout<<"SAMPLES "<<reps<<" "<<ecalls<<" "<<evals<<" "<<blocks<<" "<<curves<<"\n";
    for(int c=0;c<2;c++){
        I x=c?u.hi:u.lo;
        auto&F=height[c];I total=0,peak=0;
        for(int j=0;j<u.n;j++){
           I code=j/(u.n/u.m),v=0;
           for(auto&b:u.bands){
                I w=b.weight;
                if(code<b.beta)v+=ceiling(B(w)*b.beta,u.m);
                else if(code<b.start)v+=ceiling(B(w)*b.beta,2*u.m);
                else if(code<b.end){
                   I R=u.n/u.m;
                   B L=B(w)*b.beta*(B(u.n)*x+B(b.end*R-j)*1000000);
                   v+=ceilDiv(L,B(2)*1000000*u.n*(b.end-b.start));
                }
           }
           F[j]=max(I(2)*v,F[j]+3*minimum);
           total+=F[j];if(j==0)peak=F[j];
        }
        cout<<"END "<<x<<" "<<income[c]<<" "<<slack[c]<<" "<<peak<<" "<<total<<"\n";
        cout<<"PRICES";for(I f:F)cout<<" "<<f;cout<<"\n";
    }
 }
};
int main(int argc,char**argv){
 test(argc>=2);
 static Unary lib;
 for(int a=1;a<argc;a++){
    auto start=clock();ecalls=evals=blocks=curves=0;
    Proof p{{},{},{},0,lib};
    p.input.read(argv[a]);p.start();
    I r=p.input.e,den=p.input.D;
    for(;;){
       p.run(r);if(2*r==3*LUNIT)break;
       r=min(3*LUNIT/2,r+r/den);
       if(p.reps%5000==0)cerr<<"visited "<<p.reps<<" l "<<r<<" blocks "<<blocks<<" seconds "<<double(clock()-start)/CLOCKS_PER_SEC<<"\n";
    }
    p.output();cout<<flush;
    cerr<<"verified "<<argv[a]<<" seconds "<<double(clock()-start)/CLOCKS_PER_SEC<<"\n";
 }
}

