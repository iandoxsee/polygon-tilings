// Deterministic parity tests for the real signed split. Build with C++17.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using ll = long long;
#ifdef NDEBUG
#error assertions required
#endif
struct Trace {
    ll M, scale, inv, ph;
    vector<ll> divs;
    Trace(ll m, ll E):M(m), scale(m), inv(1), ph(m), divs{1} {
        ll v=m;
        for(ll p=3;p*p<=v;p+=2) if(v%p==0){
            include(p);
            while(v%p==0) v/=p;
        }
        if(v>1) include(v);
        while(E>1){
            assert(E%2==0);
            E/=2;
            inv=(inv%2? inv+M:inv)/2;
        }
    }
    void include(ll p) {
        scale/=p;
        ph=ph/p*(p-1);
        int d=divs.size();
        for(int i=0;i<d;++i) divs.push_back(divs[i]*p);
    }
    int G(ll j) const {
        // G_E(j) = G_1(j/E). Evaluate a prefix of the Ramanujan parity.
        ll i=j*inv%M;
        ll r=ph/2;
        if(i>0) for(ll d:divs) r^=(i-1)/(scale*d);
        return r&1;
    }
};

bool survives(int N, int D, int a, int type) {
    // type 0,1 correspond to c^2 odd, equal to 1,3 mod 4 respectively.
    // type 2 corresponds to valuation one on c^2.
    const int e=max(4,1<<a);
    const int E=type==2 ? e/2 : e;
    if(N==1) {
        int M=lcm(3,D);
        if(E>=6*M) return false;
        Trace g(M,E);
        int v=-1;
        for(int k=1;k<E;k+=2){
            int y=k;
            while(y%3) y+=E;
            int z=g.G(k)^g.G(y/3);
            if(v>=0 && v!=z) return false;
            v=z;
        }
        return true;
    }
    assert(D>1 && gcd(N,D)==1);
    Trace g(ll(N)*D,E);
    int v=-1;
    int lo=1, hi=E;
    if(a<2 || (a==2 && type==2)) {
        int l=a==0 ? 0 : a==1 ? 2 : 1;
        int u=type==2 ? e/4 : type*e/2;
        lo=(e+e/2-l-u)%E;
        hi=lo+1;
    }
    for(int k=lo;k<hi;k+=2) for(int j=1;j<N;++j) if(gcd(j,N)==1) {
        int z=g.G(k+ll(D)*j);
        if(v>=0 && v!=z) return false;
        v=z;
    }
    return true;
}
int main(){
    const int limit=1211, maxN=1700000;
    static_assert(1LL*maxN*maxN>3LL*(8*limit)*(8*limit)*(8*limit));
    vector<int> phi(maxN+1), mult(maxN+1,1), Ns;
    iota(phi.begin(),phi.end(),0);
    for(int p=3;p<=maxN;p+=2) if(phi[p]==p){
        for(int j=p;j<=maxN;j+=2*p) phi[j]-=phi[j]/p;
        for(ll j=ll(p)*p;j<=maxN;j+=2LL*p*p) mult[j]*=2;
    }
    for(int n=3;n<=maxN;n+=2) if(phi[n]<=8*mult[n]*limit) Ns.push_back(n);
    ll tests=0, misses=0, largest=0;
    int classes=0;
    int counts[3][2]={};
    for(int d=1;d<=limit;d+=2) if(mult[d]==1) {
        ++classes;
        ll last[3]={30,30,30};
        auto check=[&](int N,int D,int a) {
            ll n=ll(N)<<a;
            if(n<=30) return;
            ++tests;
            largest=max(largest,n);
            for(int t=0;t<=2;t++) if(survives(N,D,a,t)) {
                ++misses;
                last[t]=max(last[t],n);
            }
        };
        for(int a=0;(1<<a)<36*d;++a) check(1,d,a);
        for(int N:Ns){
            int D=d/gcd(N,d);
            if(D==1) continue; // inherited D=1 exclusion at order >=25
            for(int a=0;(ll(phi[N])<<a)<=8LL*mult[N]*D;++a) check(N,D,a);
        }
        cout<<d;
        for(int t=0;t<3;t++){
            cout<<" "<<last[t];
            counts[t][0]+=(last[t]<=606);
            counts[t][1]+=(last[t]<=1212);
        }
        cout<<"\n";
    }
    for(int t=0;t<3;t++) cout<<"type "<<t<<", last <=606: "<<counts[t][0]<<", last <=1212: "<<counts[t][1]<<"\n";
    cout<<"D0 limit "<<limit<<", classes "<<classes<<", candidate (D0, order) pairs above 30 "<<tests
        <<", largest order "<<largest<<", unresolved triples "<<misses<<"\n";
}
