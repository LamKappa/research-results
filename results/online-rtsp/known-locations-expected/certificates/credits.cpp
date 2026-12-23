// In this edition, take profile stems from the command line and optionally
// emit one ordered list of accessed (action, quota) keys per table.
// Independent all-representative scalar calculation; no submitted source headers.
// The lower numerical convention defining Z_17 is recomputed on the frozen 2^-43 lattice.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iomanip>
#include <map>
#include <set>
#include <string>
#include <vector>
#include <cstdlib>
#ifdef NDEBUG
#error keep assertions enabled
#endif
using namespace std;
using i=int64_t;
using wide=__int128_t;
constexpr i Q=819200,H=i(1)<<43,clockbase=3200000000000LL,P=i(1)<<27,TK=10000000L,L=100000000;
constexpr wide normal=wide(clockbase)*P*TK/10000000000LL;
constexpr i step=H/32768;
inline i low(wide n,wide d){return i(n/d-(n<0&&n%d!=0));}
inline i top(wide n,wide d){return -low(-n,d);}
inline i lo(i x,i y=Q){return low(wide(x)*H,y);}
inline i hi(i x,i y=Q){return top(wide(x)*H,y);}
inline i mult(i x,i y){assert(x>=0&&y>=0);return i(wide(x)*y/H);}
inline i multUp(i x,i y){assert(x>=0&&y>=0);return top(wide(x)*y,H);}
struct Exp {
    i l[98305]={H},u[98305]={H};
    // Outward Taylor with a single division for each integer coefficient.
    static i lhs(i m){
        i r=low(wide(m)*m,2*H),s=top(wide(m)*m,2*H);
        return H-m+r-top(wide(s)*m,3*H);
    }
    static i rhs(i m){return H-m+top(wide(m)*m,2*H);}
    Exp(){
        i a=lhs(step),b=rhs(step);
        for(i n=1;n<=98304;n++){l[n]=mult(l[n-1],a);u[n]=multUp(u[n-1],b);}
    }
    i lower(i z){assert(0<=z&&z<=3*H);return mult(l[z/step],lhs(z%step));}
    i upper(i z){assert(0<=z&&z<=3*H);return multUp(u[z/step],rhs(z%step));}
};
static Exp expo;
using Ticket=array<int,4>;
// Independent upper bounds on the true fee at z=0, with no secants in k.
static i sqrt_below(wide t){
    i left=0,right=8*H;
    assert(t>=0&&t<wide(right)*right);
    while(left+1<right){i m=(left+right)/2;if(wide(m)*m<=t)left=m;else right=m;}
    return left;
}
static i upperLog(i p,i q){
    if(!p)return 0;
    assert(p>0&&p<q);
    i u=hi(p,2*q-p);assert(10*u<=9*H+10);
    i square=multUp(u,u),r=u,sum=0;
    const int count=u*2<H?32:217;
    for(int j=0;j<count;j++){
        sum+=top(2*r,2*j+1);
        r=multUp(r,square);
    }
    return sum+top(wide(2)*r*H,wide(2*count+1)*(H-square));
}
static i plateau(i b,i z,i d,i front,bool negative){
    // All A values use their directed upper bound: B(k)>=0 permits this.
    // w goes from d/(100Q) to 1 (or 4/3). T=(Q-z)/Q + z*w/Q.
    i W=300*Q,left=3*d,right=negative?4*W/3:W;
    i K=hi(2*b,Q-z);
    if(!left)return K+front;
    if(left==right)return K;
    i v=Q-z;
    i p=lo(2*b*z,Q*Q),q=hi(2*b*z,Q*Q);
    i Cdown=low(wide(front)*left,W),Cup=top(wide(front)*left,W);
    auto U=[&](i w){return v*W+z*w;};
    // Derivative sign equals sign of d*A*T^2 - 2*b*Z*w^2.
    i l0=hi(U(left),Q*W),l1=lo(left,W);
    if(multUp(Cup,multUp(l0,l0))<=mult(p,mult(l1,l1)))return K;
    i r0=lo(U(right),Q*W),r1=hi(right,W);
    if(mult(Cdown,mult(r0,r0))>=multUp(q,multUp(r1,r1))){
        return max(K,top(wide(front)*(right-left),right)+hi(2*b*W,U(right)));
    }
    // AM-GM gives the unconstrained maximum (or a safe overestimate).
    i L=low(wide(Cdown)*z,Q),A=top(wide(Cup)*z,Q);
    i sub=2*sqrt_below(wide(lo(2*b))*L);
    return max(K,front+top(wide(hi(2*b)+A-sub)*Q,v));
}
struct Price{int gain=0,prem=0;bool valid=false;i first=0;};
static map<Ticket,vector<Price>> db;
static i seen=0,visits=0,grid=0,evals=0,actualcurves=0,blocks=0;
static map<int,i> classes;
static Price compute(const Ticket&op,i time){
    auto [type,q,v,h]=op;
    i b=time*q/10,a=100*time-b;
    i A=lo(a),B=lo(b),C=hi(a),D=hi(b);
    i g=0,J=0,fee=0;
    if(type==2||type==3){
        i theta=expo.upper(mult(lo(3,4),A));
        g=B+mult(lo(2,3),mult(H-D,max(i(0),H-theta)));
        fee=multUp(H-B,H-expo.lower(multUp(hi(3,4),C)))+2*D;
    }else if(type==4){
        i ul=mult(lo(3*h,400),A),uh=multUp(hi(3*h,400),C);
        i vl=mult(mult(lo(v,100),B),B+lo(1,10));
        i vh=multUp(multUp(hi(v,100),D),D+hi(1,10));
        g=B+A/2-H+low(wide(expo.lower(vh))*(H+vl),3*H)+low(wide(2)*expo.lower(vh+uh)*(H+ul+vl),3*H);
        i thetaup=expo.upper(vl+ul),sigmaup=top(expo.upper(vl)+2*thetaup,3);
        fee=multUp(thetaup,upperLog(3*a,4*Q))+multUp(2*sigmaup,upperLog(2*b,2*Q-a));
    }else{
        assert(type==13||type==17||type==19);
        i d=min(i(100)*Q,b*v),z=a;
        i front=0;
        if(type==13){
            front=C;
            z=2*a/3;
            J=multUp(H-lo(d,100*Q),H-A);
        }
        if(type==19){J=multUp(2*C,hi(3*d,400*Q));front=2*C;}
        if(type==17){
            i pl=mult(lo(3*h,400),A),ph=multUp(hi(3*h,400),C);
            i y=A/2-multUp(hi(2,3),max(i(0),H-mult(expo.lower(ph),H+pl)));
            z=low(wide(y)*Q,H);front=multUp(expo.upper(pl),upperLog(3*a,4*Q));
        }
        assert(0<=z&&z<=a&&10*(Q-z)>=Q);
        i f=min(b,(Q-z)/2),k=min(f,max(i(0),(2*b-Q+z)*5/4));
        if(10*b>=7*(Q-z))k=f;
        assert(f>0&&k<=f&&2*f<=Q-z&&(k==f||10*b<7*(Q-z)));
        g=B+mult(H-hi(d,100*Q),lo(z));fee=plateau(b,z,d,front,type==19);
    }
    classes[type]++;seen++;
    assert(0<=fee&&fee<10*H);return {int(low(g,H/P)),int(top(J,H/P)),true,fee};
}
struct MenuLine{int id,n;};
using Row=vector<MenuLine>;
struct MenuKnot{i width;vector<Row> line;};
struct Params{
    i lo,hi,z,d,tiny,inside,outside,angle,N,nf,nc;
    vector<Ticket> tickets;
    vector<MenuKnot> knots;
    vector<vector<unsigned char>> visited;
    vector<vector<Price>*> costs;
    i rows,cp0,cp1,res,external=0;
    Params(const string& name){
        ifstream f(name);assert(f);
        i ver,na,nb,nr;f>>ver>>lo>>hi>>z>>d>>tiny>>inside>>outside>>angle>>N>>nf>>nc;
        assert(ver==16401&&d>=1000&&tiny>=d);
        f>>na>>nb>>nr;
        rows=inside+outside;
        cp0=(lo+1500*z)*3200000;
        cp1=top(wide(hi+1500*z)*10*(d+1),d)*320000;
        res=clockbase/angle;assert(res*angle==clockbase);
        assert(cp0>=clockbase/2&&cp1>=cp0);
        for(i k=0;k<na;k++){
            Ticket t;for(auto&v:t)f>>v;
            tickets.push_back(t);
            if(db[t].empty())db[t].resize(8193);
            costs.push_back(&db[t]);
            visited.emplace_back(8193,0);
        }
        for(i k=0;k<nb;k++){i b,u,v,w;f>>b>>u>>v>>w;external+=top(w*b,nc);}
        for(i k=0;k<nr;k++){
            MenuKnot b;f>>b.width;
            for(i j=0;j<rows;j++){
                i len;f>>len;Row line(len);
                for(auto&u:line)f>>u.id>>u.n;
                b.line.push_back(std::move(line));
            }
            knots.push_back(std::move(b));
        }
        string tail;assert(!(f>>tail));
    }
};
struct Aggregate {
    Params p;
    i reps=0,cells=0,items=0,curves=0,clusters=0;
    i gmin=1000000000000L,gmax=0,emax=0,rmin=0,emaxat=0;
    i G_at=0,E_at=0;
    i ell,width,base;
    bool inner;
    wide gain,premium,charge0;
    i H0=-100000000000L;
    Row current;
    explicit Aggregate(const string& name):p(name){}
    i quota(i a)const{
        // For equally wide cells, k>=1 has volume min(width,[S+width-right-kP1]+).
        // At k>=3 this is zero. The first inner occurrence contributes min(S,left).
        i left=base+a*p.res;
        i cap=clockbase+width-left-p.res;
        i x=inner?min(clockbase,left):min(width,max(i(0),cap));
        if(cap>p.cp1){
            x+=min(width,cap-p.cp1);
            if(cap>2*p.cp1)x+=min(width,cap-2*p.cp1);
        }
        return x>=ell?8192:x*8192/ell;
    }
    inline void add(i len,i work,i num){
        if(!work||!num)return;
        cells+=num;items+=num*current.size();clusters++;
        for(auto row:current){
            auto& score=(*p.costs[row.id])[work];
            if(!p.visited[row.id][work]){
                p.visited[row.id][work]=1;curves++;
                if(!score.valid)score=compute(p.tickets[row.id],work);
            }
            wide weight=wide(len)*row.n*num;
            gain+=weight*score.gain;premium+=weight*score.prem;charge0+=weight*score.first;
        }
    }
    void batch(i a,i u,i b,i v){
        if(u==v){add(p.res,u,b-a+1);return;}
        assert(inner?u<v:u>v);
        if(b-a<=14){
            i from=a,k=u;
            for(i j=a+1;j<=b;j++){
                i l=j==b?v:quota(j);
                if(k!=l){add(p.res,k,j-from);from=j;k=l;}
            }
            add(p.res,k,b-from+1);return;
        }
        i c=(a+b)/2;
        batch(a,u,c,quota(c));
        batch(c+1,quota(c+1),b,v);
    }
    void one(i r,const MenuKnot& A,const MenuKnot& B){
        reps++;ell=r*(clockbase/L);width=ell*p.z/1000;
        gain=premium=charge0=0;
        assert(width<=p.cp1&&p.cp1>=clockbase/2);
        auto boundary=[&](i j){return j<=p.inside?width*j/p.inside:min(p.cp0,width+(j-p.inside)*clockbase/p.outside);};
        for(i k=r==p.tiny?p.inside:0;k<p.rows;k++){
            inner=k<p.inside;
            base=boundary(k);i end=boundary(k+1);
            if(base>=end)continue;
            current.clear();
            const auto &l=A.line[k],&h=B.line[k];
            size_t x=0,y=0;
            while(x<l.size()||y<h.size()){
                int next=min(x<l.size()?l[x].id:99999,y<h.size()?h[y].id:99999);
                i q=0;
                if(x<l.size()&&l[x].id==next)q+=l[x++].n*(B.width-r);
                if(y<h.size()&&h[y].id==next)q+=h[y++].n*(r-A.width);
                q/=(B.width-A.width);
                if(q>0)current.push_back({next,int(q)});
            }
            if(current.empty())continue;
            i count=(end-base)/p.res;
            if(count)batch(0,quota(0),count-1,quota(count-1));
            i start=base+count*p.res;
            if(start<end){
                i all=0;
                for(i j=0;j<6;j++){
                    i right=(inner&&!j?start:end)+j*p.cp1;
                    all+=max(i(0),min(clockbase,right)-max(i(0),right-width));
                }
                add(end-start,min(i(8192),all*8192/ell),1);
            }
        }
        i G=low(wide(low(gain,normal))*p.d,10*(p.d+1));
        i E=top(wide(top(premium,normal))*p.d,10*(p.d+1));
        i upper=top(wide(top(charge0,normal*(H/P)))*p.d,10*(p.d+1));
        H0=max(H0,2*upper-3*G);
        if(G<gmin){gmin=G;rmin=r;}
        gmax=max(gmax,G);
        if(3*G+2*E>emax){emax=3*G+2*E;emaxat=r;G_at=G;E_at=E;}
    }
    void execute(const string& name,const string& path){
        size_t k=1;
        for(i r=p.tiny;;r=min(i(150000000),r*(p.d+1)/p.d)){
            while(p.knots[k].width<r)k++;
            one(r,p.knots[k-1],p.knots[k]);
            if(r==150000000)break;
        }
        ifstream in(path);string tag;i x;
        in>>tag;assert(tag=="PROFILE");
        for(i j=0;j<7;j++)in>>x;
        in>>tag;assert(tag=="CASH");
        for(i value:{gmin,gmax,rmin,emax}){in>>x;if(value!=x){cerr<<name<<" expected "<<x<<" got "<<value<<endl;abort();}}
        in>>tag;assert(tag=="SAMPLES");
        for(i value:{reps,cells,items}){in>>x;assert(x==value);}
        in>>x>>x;assert(x==curves);
        i peak;in>>tag>>x>>x>>x>>peak;assert(tag=="END");
        i check=max(2*p.external,H0+3*gmin);
        if(check>peak){cerr<<name<<" independent zero estimate "<<check<<" above saved "<<peak<<"\n";abort();}
        cout<<name<<" "<<reps<<" "<<cells<<" "<<items<<" "<<curves<<" "<<clusters<<" "<<gmin<<" "<<gmax<<" "<<rmin<<" "<<emax<<" "<<emaxat<<" "<<G_at<<" "<<E_at<<" "<<check<<" "<<peak<<"\n"<<flush;
        visits+=reps;grid+=cells;evals+=items;actualcurves+=curves;blocks+=clusters;
    }
};
int main(int argc,char**argv){
    cout<<"table representatives phase_cells tickets curves quota_groups low high argmin combined_peak peak_at peak_G peak_E direct_H0 saved_H0\n";
    string root="";
    assert(argc>1);
    const char* dir=getenv("RTSP_AUDIT_KEYS");
    for(int j=1;j<argc;j++){
        string s=argv[j];
        assert(!s.empty() && s.find_first_not_of("ABCT0123456789")==string::npos);
        Aggregate a(root+"profiles/"+s+".txt");
        a.execute(s,root+"outputs/"+s+".txt");
        if(dir){
            ofstream out(string(dir)+"/"+s+".keys");
            assert(out);
            for(size_t id=0;id<a.p.visited.size();id++)
                for(int k=1;k<=8192;k++)
                    if(a.p.visited[id][k])out<<id<<' '<<k<<'\n';
            out.close();assert(out);
        }
    }
    cout<<"SUMMARY tables="<<argc-1<<" representatives="<<visits<<" phases="<<grid<<" tickets="<<evals<<" curves="<<actualcurves<<" independent_cells="<<seen<<" quota_groups="<<blocks;
    for(auto [a,b]:classes)cout<<" family"<<a<<"="<<b;
    cout<<"\n";
}
