// SPDX-License-Identifier: Apache-2.0
// Integer expansion of the endpoint maximum at every ordered pair of knots.
// No packed lanes, denominator cancellation, symmetry or optimizer.
// All products in the final comparison use signed 128-bit integers.
// |B|,|C| <= 630.  |e| <= 216*10^9.  The signed numerator stays below
// 2*P*630+14*90*P+(1200+630)*2*P < 2*10^15.  The scaled prices
// have magnitude <=10^10, so the entire cross-product is below 5*10^25.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <string>
#include <stdexcept>
using namespace std;
using Z=long long;
using Long=__int128;
static constexpr Z P=6000LL*6000*6000, G=1200;
static constexpr Z den=10000000000LL;
static Z E[3][31], L[3][31], rent[4];
static Z readBetween(Z lo,Z hi){
    Z x;
    if(!(cin>>x) || x<lo || x>hi)throw runtime_error("integer outside header/domain");
    return x;
}
static string decimal(Long n){
    if(n<0)return "-"+decimal(-n);
    string s;
    do {s+=char('0'+int(n%10));n/=10;}while(n);
    reverse(s.begin(),s.end());return s;
}
struct Triple{
    array<Z,3> v;
    Z price[4]{}, e[4]{};
    Triple(int a,int b,int c):v{a,b,c}{
        for(int h=0;h<=3;++h){
            for(int j=0;j<3;++j)price[h]+=(j<h?L:E)[j][v[j]];
            e[h]=Z(6000-(h==0?72*a:0))*(6000-(h<=1?72*b:0))*
                 (6000-(h<=2?72*c+5*a:0));
        }
    }
};
static void show(const Triple&t){
    cout<<t.v[0]<<","<<t.v[1]<<","<<t.v[2];
}
struct Gap {
    Long best=Long(1)<<120;
    Z count=0, argx=0,argy=0,k=0,l=0;
    void push(Long z,Z x,Z y,int s,int t){
        ++count;
        if(z<best){best=z;argx=x;argy=y;k=s;l=t;}
    }
};
int main()try {
    readBetween(30,30);readBetween(den,den);
    const Z low=10000*readBetween(728578,728578);
    const Z high=10000*readBetween(759437,759437);
    for(auto&r:rent)r=readBetween(0,den);
    for(int j=0;j<3;++j){
        for(auto&a:E[j])a=readBetween(-den,0);
        for(auto&a:L[j])a=readBetween(-den,0);
    }
    cin>>ws;
    if(!cin.eof())throw runtime_error("trailing data");
    vector<Triple> tab;
    for(int a=0;a<=30;++a)for(int b=a;b<=30;++b)for(int c=b;c<=30;++c)
        tab.emplace_back(a,b,c);
    Gap gap[5];
    for(size_t xx=0;xx<tab.size();++xx)for(size_t yy=0;yy<tab.size();++yy){
        const Triple&x=tab[xx];const Triple&y=tab[yy];
        Z u[3],sum=0;
        for(int j=0;j<3;++j){u[j]=7*max(x.v[j],y.v[j]);sum+=u[j];}
        Z C=0;
        for(int i=0;i<=3;++i){
            const Z B=sum-C;
            const Long rhs=Long(P)*G*(2*rent[i]+x.price[i]+y.price[i]);
            for(int k=0;k<=i;++k)for(int l=0;l<=i;++l){
                Z award=0;
                for(int j=0;j<i;++j)award+=max(k<=j?x.e[k]*x.v[j]:0,l<=j?y.e[l]*y.v[j]:0);
                const Z num=2*P*B+14*award-(G+B-C)*(2*P-x.e[k]-y.e[l]);
                const Long a=rhs-Long(num)*high,b=i?0:rhs-Long(num)*low;
                if(a<0 || b<0){
                    cout<<"violation "<<i<<" "<<k<<" "<<l<<" ";show(x);cout<<" ";show(y);
                    cout<<" high="<<decimal(a)<<" low="<<decimal(b)<<"\n";
                    return 1;
                }
                gap[i+1].push(a,xx,yy,k,l);
                if(i==0)gap[0].push(b,xx,yy,k,l);
            }
            if(i<3)C+=u[i];
        }
    }
    Z count=0;
    for(int h=0;h<5;++h){
        auto&t=gap[h];
        count+=t.count;
        cout<<"band="<<max(0,h-1)<<" mode="<<(h?"high":"low")<<" count="<<t.count
            <<" min="<<decimal(t.best)<<" k="<<t.k<<" l="<<t.l<<" X=";
        show(tab[t.argx]);cout<<" Y=";show(tab[t.argy]);cout<<"\n";
    }
    cout<<"triples="<<tab.size()<<" pairs="<<tab.size()*tab.size()<<" comparisons="<<count
        <<" denominator="<<decimal(2*Long(P)*G*den)<<"\n";
    if(tab.size()!=5456 || count!=5456LL*5456*31)throw runtime_error("count");
    return 0;
} catch(const exception&e){cerr<<"invalid data: "<<e.what()<<"\n";return 2;}
