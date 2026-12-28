// Adapted from paley-segments.cpp. Only ranks greater than 2.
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
    U sum=0;
    #pragma omp parallel for reduction(+:sum) schedule(dynamic)
    for(U lo=0;lo<(1ULL<<32);lo+=1<<20){
        U end=lo+(1<<20);
        vector<char> ok((end-lo)/8,1);
        for(U p:primes){
            U x=max(p*p,(lo+p-1)/p*p);
            while(x%8!=1)x+=p;
            for(;x<end;x+=p*8)ok[(x-lo)/8]=0;
        }
        for(U q=lo+1;q<end;q+=8)if(q>1&&ok[(q-lo)/8]){
            ++sum;
            for(U c=1;c<16;c+=2){
                if(c%q==0 || (c*c+1)%q==0)continue;
                U a=1,b=2*c%q;
                for(U j=2;;j++){
                    if(!b){
                        #pragma omp critical
                        cout<<c<<" "<<q<<" "<<j<<endl;
                        break;
                    }
                    if(jac(b,q)<0)break;
                    if(j>=q+1)abort();
                    U d=(a+2*c*b)%q;
                    a=b;b=d;
                }
            }
        }
    }
    cerr<<sum<<" primes per parameter\n";
    if(sum!=50817342)abort();
}
