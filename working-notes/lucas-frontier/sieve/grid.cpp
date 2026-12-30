// Split progressions of exponents by each new row period.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Z=long long;
Z power(Z x,Z k,Z mod){
    Z v=1;
    while(k){ if(k&1) v=v*x%mod; k/=2; x=x*x%mod; }
    return v;
}
int W_inv(Z u,Z n){
    Z x=1,y=0,v=n;
    while(v){
        Z k=u/v;
        u-=k*v;swap(u,v);
        x-=k*y;swap(x,y);
    }
    if(u!=1)return 0;
    x=(x%n+n)%n;
    return min(x,n-x)&1;
}
struct Candidate{int t,bits;}; // 1 for zero, 2 for the dyadic target
using List=vector<Candidate>;
Z rows=0;
int largest=0;
struct Grid{
    int m,p,q;
    vector<int> A,B,V;
    Grid(int m,int p,int q):m(m),p(p),q(q),A(m+1),B(m+1){
        for(int i=1;i<=m;i++){
            int ok=gcd(i,m)==1;
            A[i]=A[i-1]^ok;
            B[i]=(i<q?0:B[i-q])^ok;
            if((m/q)%i==0)V.push_back(i);
        }
    }
    int count(int x,int r){
        if(!r)return A[x];
        return x<r?0:B[x-(x-r)%q];
    }
    void filter(int a,int c,Z X,List &T){
        rows++;
        int d=0;
        Z N=m*X;
        for(int v:V)
            d^=W_inv(a,N/v)^W_inv(a+c*(N/q),N/v);
        int z=q-power(2*c,q-2,q);
        int i=1,f=0,g=0,j=0;
        for(auto [t,bits]:T){
            while(Z(i)*p<Z(a)*q*t){
                int r=Z(i)*z%q;
                int lo=(Z(i)*(N/q)/(2*a))%m;
                f^=count(lo,r);
                g^=count(m/2,r);
                i+=2;
            }
            int y=f^((t&1)*g);
            bits &= (y==0) | ((y==d)<<1);
            if(bits)T[j++]={t,bits};
        }
        T.resize(j);
    }
    bool verify(Z b,Z step,int a,const List &T){
        if(a%p==0)++a;
        if(a>20||a>=m/q*p){
            cerr<<"remaining m,p,b,step,t,bits "<<m<<" "<<p<<" "<<b<<" "<<step
                <<" "<<T[0].t<<" "<<T[0].bits<<endl;
            return false;
        }
        largest=max(largest,a);
        Z mod=2*a*q,start=power(p,b,mod),u=power(p,step,mod);
        Z period=1;
        for(Z x=start*u%mod;x!=start;x=x*u%mod){
            ++period;assert(period<=mod);
        }
        Z x=start;
        for(Z j=0;j<period;j++,x=x*u%mod){
            List R=T;
            for(int c=1;c<min(q,25)&&!R.empty();c++)
                filter(a,c,x+mod,R);
            if(!R.empty()&&!verify(b+j*step,step*period,a+1,R))return false;
        }
        return true;
    }
};
int main(int argc,char**argv){
    int limit=argc>1?stoi(argv[1]):15001;
    if(limit<15||limit>15001)return 2;
    int radicals=0,tests=0;
    for(int m=15;m<=limit;m+=2){
        vector<int> primes;
        int h=m;
        for(int p=3;p<=h;p+=2)if(h%p==0){
            h/=p;
            if(h%p==0){primes.clear();break;}
            primes.push_back(p);
        }
        if(primes.size()<2)continue;
        radicals++;
        for(int p:primes){
            tests++;
            List T;
            for(int t=1;t<p;t++)T.push_back({t,3});
            if(!Grid(m,p,primes.back()).verify(1,1,1,T))return 1;
        }
    }
    cout<<radicals<<" radicals, "<<tests<<" single-prime lifts, "<<rows
        <<" rows, largest a "<<largest<<endl;
}
