// g++ -std=c++17 -O3 peel15.cpp -lgmpxx -lgmp -o /tmp/peel15
// /tmp/peel15 100000
#include <gmpxx.h>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cassert>
#include <algorithm>
using namespace std;
int power(long long a,int n,int p){
    long long b=1;
    for(;n;n>>=1,a=a*a%p) if(n&1)b=b*a%p;
    return (int)b;
}
vector<int> factors(int n){
    vector<int> f;
    for(int i=2;i<=n/i;i++)if(n%i==0){
        f.push_back(i);
        while(n%i==0)n/=i;
    }
    if(n>1)f.push_back(n);
    return f;
}
void delta(mpz_class &z,int k,int n){
    mpz_class u=z>>(unsigned long)k,v=z<<(unsigned long)(n-k);
    mpz_fdiv_r_2exp(v.get_mpz_t(),v.get_mpz_t(),n);
    z^=u|v;
}
bool test(int p,const vector<int>& primes,const vector<char>& live){
    auto f=factors(p-1);
    int g=2;
    while(any_of(f.begin(),f.end(),[&](int q){return power(g,(p-1)/q,p)==1;}))g++;
    int n=(p-1)/2,m=n;
    while(m%2==0)m/=2;
    vector<int> logs(p);
    int width=1;
    while((1<<width)<=n)width++;
    mpz_class y=0,z=0;
    for(int i=0,a=1;i<n;i++){
        logs[a]=logs[p-a]=i;
        int b=(long long)a*g%p;
        if((a^b)&1)mpz_setbit(y.get_mpz_t(),i*width);
        a=b;
    }
    for(int i=p/4+1;i<=n;i++)mpz_setbit(z.get_mpz_t(),((n-logs[i])%n)*width);
    z*=y;
    mpz_class w=0;
    for(int i=0;i<n;i++)if(mpz_tstbit(z.get_mpz_t(),i*width)!=mpz_tstbit(z.get_mpz_t(),(i+n)*width))
        mpz_setbit(w.get_mpz_t(),i);
    if(p<300){
        int odd=g%2?g:g+p;
        for(int i=0;i<n;i++){
            long long x=power(g,i,p);int bit=0;
            for(int j=p/4+1;j<=n;j++)bit^=(x*j*odd/p-x*j/p)&1;
            assert(bit==mpz_tstbit(w.get_mpz_t(),i));
        }
    }
    // Kill all primary components except the primitive m-th roots.
    mpz_class u=w;
    for(int q:f)if(q!=2)delta(u,n/q,n);
    for(int t:primes)if(t!=p && live[t]){
        int k=logs[t%p];
        if(!k)return false;
        if(k%m==0)delta(u,k,n);
    }
    if(u!=0)return true;
    for(int t:primes)if(t!=p && live[t]){
        delta(w,logs[t%p],n);
        if(w==0)return false;
    }
    return w!=0;
}
int main(int argc,char **argv){
    int B=argc==2?atoi(argv[1]):100000;
    assert(B>=7 && B<=1000000);
    vector<char> live(B+1,1);
    vector<int> primes;
    for(int i=2;i<=B;i++)if(live[i]){
        primes.push_back(i);
        for(int j=i+i;j<=B;j+=i)live[j]=0;
    }
    reverse(primes.begin(),primes.end());
    int ct=primes.size()-3,old=-1;
    printf("B %d, excluding 2 3 5, start %d\n",B,ct);
    while(ct!=old && ct){
        old=ct;
        for(int p:primes)if(p>5 && live[p] && test(p,primes,live)){
            live[p]=0;--ct;
        }
        printf("remaining %d\n",ct);fflush(stdout);
    }
    if(ct)for(int p:primes)if(p>5 && live[p])printf(" %d",p);
    return ct!=0;
}
