// Exact search for prime-order periods of quarter-floor changes.
// g++ -O3 -std=c++17 -Wall -Wextra periods.cpp -o periods
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Z = int64_t;

Z power(Z x, Z e, Z m) {
    Z r=1;
    for(;e;e/=2,x=x*x%m) if(e%2) r=r*x%m;
    return r;
}
// sum floor((a*i+b)/m), 0 <= i < n, modulo two
int floorbit(Z n,Z m,Z a,Z b){
    int h=0;
    for(;;){
        h^=((n>>1)&1)&(a/m);
        h^=(n&1)&(b/m);
        a%=m; b%=m;
        Z y=a*n+b;
        if(y<m)return h;
        n=y/m; b=y%m;
        swap(a,m);
    }
}
struct Local {Z q,phi,id;};
vector<int> sp;
Z m;
vector<Local> loc;
vector<Z> levels;
Z tried=0,exceptions=0,worst=0,worst_m=0,checked=0;
int F(Z x){
    x%=m;
    if(x%2==0)x+=m;
    int h=0;
    for(Z v:levels){
        Z a=v/4+1;
        h^=floorbit(v/2-v/4,v,x,a*x);
    }
    return h;
}
void probe(Z t,Z r){
    assert(t>1 && t<m && gcd(t,m)==1);
    Z y=power(t,r,m);
    assert(y==1 || (r==2 && y==m-1));
    tried++;
    int b=F(t); // F(1)=0
    for(Z x=2;x<m;x++){
        Z g=gcd(x,m);
        if(g==x)continue;
        int z=g==1?b:F(g*t)^F(g);
        if((F(t*x)^F(x))!=z){
            if(x>worst){worst=x;worst_m=m;}
            return;
        }
    }
    exceptions++;
    cout<<"period subgroup generator: m="<<m<<" t="<<t<<" order="<<r<<" unit bit="<<b<<endl;
    assert(m==15 && t==4 && r==2);
    // Check every multiplier at this exceptional level, including higher orders.
    for(Z a=1;a<m;a++)if(gcd(a,m)==1){
        bool period=true;
        for(Z x=1;x<m;x++)for(Z u=1;u<m;u++)if(gcd(u,m)==1)
            if((F(u*x)^F(x))!=(F(u*a*x)^F(a*x)))period=false;
        assert(period==(a==1||a==4||a==11||a==14));
    }
}
void cartesian(const vector<vector<Z>>& choices, size_t i,Z x,Z r,bool started){
    if(i==loc.size()){
        x%=m;
        if(r==2){if(x>1 && 2*x<m)probe(x,r);}
        else if(started)probe(x,r);
        return;
    }
    auto &v=choices[i];
    for(size_t j=0;j<v.size();j++){
        if(r!=2 && !started && j>1)break;
        cartesian(choices,i+1,x+v[j]*loc[i].id%m,r,started||j!=0);
    }
}
void search_level(){
    loc.clear();levels={m};
    set<Z> orders;
    bool minus=true;
    for(Z a=m;a>1;){
        Z p=sp[a],q=1;
        while(a%p==0){a/=p;q*=p;}
        Z phi=(q/p)*(p-1);
        Z id=m/q*power(m/q,phi-1,q);
        assert(id%q==1 && id%(m/q)==0);
        loc.push_back({q,phi,id});
        minus&=phi%4==0;
        for(Z w=phi;w>1;w/=sp[w])orders.insert(sp[w]);
        size_t n=levels.size();
        for(size_t j=0;j<n;j++)levels.push_back(levels[j]/p);
    }
    Z expected=0, before=tried;
    for(Z r:orders){
        Z roots=1;
        for(auto a:loc)if(a.phi%r==0)roots*=r;
        expected+=(r==2 ? roots/2-1+(minus ? roots/2:0) : (roots-1)/(r-1));
        vector<vector<Z>> choices;
        bool active=false;
        for(auto a:loc){
            vector<Z> v{1};
            if(a.phi%r==0){
                if(r==2)v.push_back(a.q-1);
                else {
                    Z h=1;
                    for(Z j=2;h==1;j++)if(gcd(j,a.q)==1)h=power(j,a.phi/r,a.q);
                    assert(power(h,r,a.q)==1);
                    // The first nonzero exponent can be normalized to 1.
                    Z lim=active?r:2;
                    for(Z j=1;j<lim;j++)v.push_back(v.back()*h%a.q);
                    active=true;
                }
            }
            choices.push_back(v);
        }
        cartesian(choices,0,0,r,false);
    }
    if(minus){
        vector<vector<Z>> choices;
        for(auto a:loc){
            Z h=1;
            for(Z j=2;h*h%a.q!=a.q-1;j++)if(gcd(j,a.q)==1)h=power(j,a.phi/4,a.q);
            choices.push_back({h,a.q-h});
        }
        cartesian(choices,0,0,2,false);
    }
    assert(tried-before==expected);
    checked++;
}
int main(int argc,char**argv){
    int N=argc>1?stoi(argv[1]):10000;
    assert(5<=N && N<=10000000);
    sp.assign(N+1,0);
    for(int i=2;i<=N;i++)if(!sp[i])for(int j=i;j<=N;j+=i)if(!sp[j])sp[j]=i;
    for(m=5;m<=N;m+=2)search_level();
    cout<<"max="<<N<<" levels="<<checked<<" prime order subgroups="<<tried
        <<" surviving subgroups="<<exceptions<<" largest first disagreement="<<worst
        <<" at m="<<worst_m<<endl;
}
