// Independent segmented check through q=2^32-1. See paley-sieve.md.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
// Binary Jacobi symbol. A zero is a survivor, never a rejection.
int jac(U a,U p){
    int s=1; a%=p;
    while(a){
        int v=__builtin_ctzll(a); a>>=v;
        if ((v&1) && (p%8==3||p%8==5)) s=-s;
        if ((a&p&3)==3)s=-s;
        U b=p%a;p=a;a=b;
    }
    return p==1?s:0;
}
int main(){
    vector<int> primes;
    for(int j=3;j<65536;j+=2){
        bool ok=true;
        for(int p:primes){if(p*p>j)break;if(j%p==0){ok=false;break;}}
        if(ok)primes.push_back(j);
    }
    // P_31 = 259717522849, so exact arithmetic fits.
    U P[32]={0,1}; for(int i=2;i<=31;i++)P[i]=2*P[i-1]+P[i-2];
    U sum=0,keep=0,peak=0;
    #pragma omp parallel for reduction(+:sum,keep) reduction(max:peak) schedule(dynamic)
    for(U lo=0;lo<(1ULL<<32);lo+=1<<20){
        U end=lo+(1<<20);
        vector<char> ok((end-lo)/8,1);
        // Mark odd prime multiples among 1 mod 8 in this segment.
        for(U p:primes){
            U x=max(p*p,(lo+p-1)/p*p);
            while(x%8!=1)x+=p;
            for(;x<end;x+=p*8)ok[(x-lo)/8]=0;
        }
        for(U q=lo+1;q<end;q+=8)if(q>1&&ok[(q-lo)/8]){
            ++sum; int j=1;
            for(;j<=31;j++)if(jac(P[j],q)!=1)break;
            if(j>31||P[j]%q==0){
                ++keep;
                #pragma omp critical
                cout<<"candidate "<<q<<endl;
            }
            else peak=max(peak,U(j));
        }
    }
    cout<<sum<<" "<<keep<<" "<<peak<<endl;
}
