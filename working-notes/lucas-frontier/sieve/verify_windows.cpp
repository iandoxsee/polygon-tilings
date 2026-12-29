// Independent finite check of the old-prime obstruction. Test every prefix
// directly against Legendre signs, with no rank or polynomial calculation.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Word=uint64_t;

static int legendre(int r, int q) {
    int64_t a=r, b=1;
    for(int e=q/2; e; e/=2) {
        if(e&1) b=b*a%q;
        a=a*a%q;
    }
    return b==1 ? 0 : 1;
}

int main() {
    constexpr int limit=100000;
    vector<bool> prime(limit+1,true),squarefree(400,true);
    for(int p=2;p*p<=limit;p++)if(prime[p]){
        for(int i=p*p;i<=limit;i+=p)prime[i]=false;
        for(int i=p*p;i<400;i+=p*p)squarefree[i]=false;
    }
    long long prefixes=0, extra=0, unresolved=0;
    int primes=0,pairs=0;
    for(int q=5;q<=limit;q+=2)if(prime[q]){
        vector<int> filters;
        for(int a=3;a*a<=q+1;a++)if(squarefree[a] &&
            ((q+1)%(a*a)==0 || (q-1)%(a*a)==0))filters.push_back(a);
        if(filters.empty())continue;
        primes++;
        vector<Word> delta(q);
        Word target=0;
        // Use an evenly spaced selection of multipliers. Each bit is an
        // exact sign, so agreement on the sample is always necessary.
        for(int i=0;i<64;i++){
            int r=1+2*((i*q)/64);
            if(r==q)r+=2;
            target|=Word(legendre(r,q))<<i;
            for(int j=1;j<q;j++) delta[j]|=Word(((int64_t(r)*j)/q)%2)<<i;
        }
        for(int a:filters){
            pairs++;
            vector<int> ok(a);
            for(int j=0;j<a;j++)ok[j]=gcd(j,a)==1;
            Word signs=0;
            // The period in the position is aq. Its sum is zero by reflection.
            // On the first q positions the denominator floor is zero.
            int t=0;
            for(int b=0;b<a;b++)for(int j=0;j<q;j++){
                if(ok[t]) signs^=delta[j];
                if(signs==target){
                    extra++;
                    // Try further coordinates by the original floors.
                    bool survives=true;
                    for(int r=3;r<2*q && survives;r+=2){
                        if(r==q)continue;
                        int bit=legendre(r,q);
                        for(int x=1;x<=b*q+j;x++)if(ok[x%a] && x%q)
                            bit^=int((int64_t(r)*x/q+x/q)%2);
                        survives=!bit;
                    }
                    if(survives){
                        unresolved++;
                        if(unresolved<=10)cout<<"survivor "<<q<<" "<<a<<" "<<b*q+j<<"\n";
                    }
                }
                if(++t==a)t=0;
            }
            prefixes+=a*q;
        }
    }
    cout<<"through "<<limit<<", primes "<<primes<<", pairs "<<pairs
        <<", prefixes "<<prefixes<<", extended "<<extra<<", unresolved "<<unresolved<<"\n";
}
