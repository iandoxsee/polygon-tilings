// v2 of the relative class number. Input one prime per test.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using W = std::uint64_t;
using Poly = std::vector<W>;
W inverse(W u){
    assert(u & 1);
    W x=1;
    for(int j=0;j<6;j++) x*=2-u*x;
    return x;
}
// Monic division. Return just the constant coefficient of the quotient.
W reduce(Poly &a, const Poly &b){
    int k=int(b.size())-1;
    assert(b[k]==1);
    W q=0;
    while(int(a.size())>k){
        q=a.back(); a.pop_back();
        if(q)
            for(int i=0;i<k;i++) a[a.size()-k+i]-=q*b[i];
    }
    return q;
}
int valuation(Poly a, Poly b){
    int v=0;
    while(true){
        int n=int(a.size())-1;
        assert(n>0 && int(b.size())<=n);
        int k=int(b.size())-1;
        while(k>=0 && !(b[k]&1)) k--;
        if(k<0){
            v+=n;
            if(v>=64) return 64;
            for(auto &x:b) x>>=1;
            continue;
        }
        if(k==0) return v;
        // Prepare a monic factor of degree k. Quotient is 1 mod 2.
        Poly h(b.begin(),b.begin()+k+1);
        W inv=inverse(h[k]);
        for(auto &x:h) x*=inv;
        W mask=(~W(0))>>v;
        if(k+1<int(b.size())){
            for(int j=0;;j++){
                assert(j<64);
                Poly r=b;
                W q=reduce(r,h);
                if(std::all_of(r.begin(),r.end(),[mask](W x){return !(x&mask);})) break;
                W s=inverse(q);
                for(int i=0;i<k;i++) h[i]+=s*r[i];
            }
        }
        reduce(a,h);
        b.swap(a); a.swap(h);
    }
}

int main(){
    int p;
    while(std::cin>>p){
        assert(3<=p && p<=10000 && p%2);
        int d=p/2;
        Poly a(d+1),b(d);
        a[0]=a[d]=1;
        for(int g=2;g<p;g++){
            int x=1, j=1;
            while(j<2*d && (x=x*g%p)!=1) j++;
            if(j!=2*d) continue;
            x=1;
            for(int i=1;i<d;i++){
                int y=x*g%p;
                b[i]=W(y-x); x=y;
            }
            b[0]=W(1+x-p);
            int v=valuation(a,b);
            assert(v<64);
            std::cout<<p<<" "<<v<<std::endl;
            break;
        }
    }
}
