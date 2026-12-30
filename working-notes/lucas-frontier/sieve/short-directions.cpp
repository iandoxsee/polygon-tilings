// Exact comparison of two rationally related interval directions modulo q.
// Ian Doxsee used Astra 6.3 extensively. Run with assertions enabled.
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>
using namespace std;
using ll=int64_t;
using W=uint64_t;
int L,R;
struct Test { int a,b; W bit; };
vector<Test> tests;
W all=0;
ll inv(ll n,int m){
    ll a=n%m,b=m,u=1,v=0;
    while(b){ll k=a/b; a-=k*b; u-=k*v;swap(a,b);swap(u,v);}
    assert(a==1);
    return (u%m+m)%m;
}
struct Lookup {
    unordered_set<W> s;
    array<W,4096> f{};
    inline int hashKey(W x){return (x*0x9e3779b97f4a7c15ULL)>>46;}
    void put(W x){s.insert(x);int i=hashKey(x);f[i>>6]|=1ull<<(i%64);}
    bool has(W x){int i=hashKey(x);return (f[i>>6]>>(i%64))&1 && s.count(x);}
};
template<bool store>
bool run(ll q,int step,Lookup& table,W extra=0) {
    vector<W> signs(R);
    struct Toggle {int a,b,k;W bit;};
    vector<vector<Toggle>> changes(2*L);
    for(auto [a,b,bit]:tests){
       int k=(2*b-ll(step)*a*inv(q,2*b)%(2*b))%(2*b);
       for(int j=0;j<R;j++) if(((2*k*j+b)/(2*b))%2)signs[j]^=bit;
       for(int s=(b%2)*L/a;s<2*L;s+=2*L/a)changes[s].push_back({a,b,k,bit});
    }
    W v=extra; ll start=0;
    for(int s=0;s<L*step;s++){
        if(s)for(auto [a,b,k,bit]:changes[s%(2*L)]){
            int z=(s*a/L+b)/2;
            int g=gcd(k,b);if(z%g)continue;
            int gap=b/g;
            int j=ll((gap-z/g%gap)%gap)*inv(k/g,gap)%gap;
            for(;j<R;j+=gap)signs[j]^=bit;
        }
        ll end=q*(s+1)/(2*L*step);
        assert(end-start>=R);
        int r=(end-start)%R;
        W x=v,f=v;
        for(int i=1;i<=R;i++){
            x^=signs[(start+i)%R];
            if(i==r)f=x;
            if constexpr(store) table.put(x);
            else if(table.has(x))return true;
        }
        assert(x==v);v=f;start=end;
    }
    assert(start==q/2);
    return false;
}
W target(ll q,int u) {
    W word=0;
    for(auto [a,b,bit]:tests){
        int t=(u*a-b*inv(q,u*a)%(u*a))%(u*a);
        ll x=(b+q*t)/(u*a);
        if(min(x,q-x)%2)word^=bit;
    }
    return word;
}
bool hit(int u,int v,int r){
    int x=min(u,v),y=max(u,v);
    Lookup table;
    for(int i=0;i<x;i++)if(gcd(r+R*i,x)==1){
        ll q=ll(2*L*R)*x+r+R*i;
        run<true>(q,x,table,x==u?target(q,u):0);
    }
    for(int i=0;i<y;i++)if(gcd(r+R*i,y)==1){
        ll q=ll(2*L*R)*y+r+R*i;
        if(run<false>(q,y,table,y==u?target(q,u):0))return true;
    }
    return false;
}
void setTests(int denom){
    L=denom;R=4*L;
    tests.clear();all=0;
    for(int a=1;a<=L;a++) for(int b=1;b<=L;b++)
        if(L%a==0&&L%b==0&&gcd(a,b)==1) {
           assert(tests.size()<63);
           W z=1ULL<<tests.size();all|=z;
           tests.push_back({a,b,z});
        }
    tests[0].bit=all-1;
}
struct Task {int u,v,r;};
bool prime(int x){
    for(int j=2;j*j<=x;j++) if(x%j==0)return false;
    return x>1;
}
int folded(ll z,int n){
    int t=z%n;
    return min(t,n-t)%2;
}
// At small q compare every projected row, then all original shifted rows as needed.
void small(int limit){
    int checked=0, second=0;
    for(int q=5;q<=limit;q+=2)if(prime(q))
    for(int p=3;p<q;p+=2)if(prime(p)){
        int n=p*q;
        vector<int> y(q/2+1);
        vector<int> D(n);
        for(int i=1;i<n;i++)for(int d:{p,q,n})
            if(gcd(i,d)==1)D[i]^=folded(inv(i,d),d);
        vector<int> J;
        for(int j=1;j<=n/2;j++)if(gcd(j,n)==1)J.push_back(j);
        bool survives=false;
        for(int len=0;len<=int(J.size());len++){
            if(len)for(int a=1;a<=q/2;a++) y[a]^=folded(a*J[len-1],q);
            bool ok=true;
            for(int a=2;a<=q/2;a++)
                if(y[a]^y[1]^D[a*p]^D[p]){ok=false;break;}
            if(!ok)continue;
            second++;
            for(int a=1;a<n-p;a++){
                int b=D[a]^D[a+p];
                for(int j=0;j<len;j++)
                    b^=folded(ll(a)*J[j],n)^folded(ll(a+p)*J[j],n);
                if(b){ok=false;break;}
            }
            survives|=ok;
        }
        assert(survives==(n==15));
        checked++;
    }
    cout<<"small prime pairs "<<checked<<", full tests "<<second<<endl;
}
int main(){
    small(312);
    vector<Task> active;
    for(int u=1;u<=16;u++)for(int v=1;v<=(u==1?36:16/u);v++)
        if(gcd(u,v)==1&&u*v>1)
           for(int r=1;r<240;r+=2)if(gcd(r,240)==1)active.push_back({u,v,r});
    for(int denom:{60,120,90,84,132,156}){

        setTests(denom);
        vector<Task> next;
        #pragma omp parallel for schedule(dynamic)
        for(int i=0;i<int(active.size());i++){
            auto [u,v,r0]=active[i];
            bool fail=false;
            for(int r=r0%gcd(R,240);r<R;r+=gcd(R,240))
                if(gcd(r,R)==1&&hit(u,v,r)){fail=true;break;}
            if(fail){
                #pragma omp critical
                next.push_back(active[i]);
            }
        }
        cout<<"denominator "<<denom<<" initial "<<active.size()<<" left "<<next.size()<<endl;

        active.swap(next);
        if(active.empty())break;
    }
    for(auto [u,v,r]:active)cout<<"remaining "<<u<<" "<<v<<" "<<r<<endl;
    return !active.empty();
}
