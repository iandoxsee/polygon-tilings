// g++ -O3 -std=c++17 largest.cpp -o largest && ./largest
// Test the full odd-order component by evaluating a single nonzero entry.
// All integer products in these bounds fit signed 64-bit arithmetic.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#include <numeric>
using namespace std;
using I=long long;
I power(I x,int k,int q){
    I a=1;
    for(;k;k/=2,x=x*x%q) if(k%2) a=a*x%q;
    return a;
}
vector<int> factors(int n){
    vector<int> v;
    for(int i=2;i*i<=n;i++) if(n%i==0){
        v.push_back(i);
        do n/=i; while(n%i==0);
    }
    if(n>1) v.push_back(n);
    return v;
}
// sum floor(a*j/m) for 1 <= j <= n
I floors(I n,I m,I a){
    if(n==0 || a==0) return 0;
    I b=a%m,h=b*n/m;
    // gcd(a,m)=1, n<m. The lattice line contains no interior points.
    return a/m*n*(n+1)/2+n*h-(h?floors(h,b,m):0);
}
int J(int q,int t){
    if(t%2==0) t+=q;
    return (floors(q/2,q,t)-floors(q/6,q,t))%2;
}
// At a small exceptional q, test h=1 directly on q, pq and prq.
int direct(int q){
    vector<int> smaller;
    for(int p=5;p<q;p+=2) if(factors(p).front()==p) smaller.push_back(p);
    auto test=[&](int m){
        bool nozero=false,nochar=(m!=q);
        for(int u=1;u<2*m;u+=2){
            if(gcd(u,m)!=1) continue;
            int bit=0;
            for(int j=m/6+1;j<=m/2;j++)
                if(gcd(j,m)==1) bit^=int(I(j)*u/m%2);
            nozero|=(bit!=0);
            nochar|=(bit!=(power(u,(q-1)/2,q)!=1));
            if(nozero && nochar) return;
        }
        cerr<<"unresolved "<<m<<'\n';exit(1);
    };
    test(q);
    int count=1;
    for(int p:smaller){
        test(q*p); count++;
        for(int r:smaller) if(r<p){test(q*p*r);count++;}
    }
    return count;
}
int main(){
    int found[2]={},tested[2]={},worst[2]={},powers=0;
    for(int q=7;q<=1000000;q+=2){
        if(factors(q).front()!=q) continue;
        int d=(q-1)/2,D=d;
        while(D%2==0) D/=2;
        if(D==1) powers++;
        int idx=d%2;
        tested[idx]++;
        vector<I> terms{1};
        for(int l:factors(D)){
            I t=1;
            for(int r=2;t==1;r++) t=power(r,(q-1)/l,q);
            assert(power(t,l,q)==1 && t!=1);
            int n=terms.size();
            for(int j=0;j<n;j++) terms.push_back(t*terms[j]%q);
        }
        if(d!=D){
            I t=1; int k=d/D;
            for(int r=2;power(t,k,q)==1;r++)t=power(r,D,q);
            int m=min(k,4);
            t=power(t,k/m,q);
            int n=terms.size();
            for(int j=n;j<m*n;j++) terms.push_back(t*terms[j-n]%q);
        }
        if(D==1){
            // Translation by 9 kills both constants and the Legendre bit.
            int n=terms.size();
            for(int j=0;j<n;j++) terms.push_back(9*terms[j]%q);
        }
        bool pass=false;
        for(int u=1;u<=d;u++){
            int bit=0;
            for(I t:terms) bit^=J(q,t*u%q);
            if(bit){
                found[idx]++;worst[idx]=max(worst[idx],u);pass=true;break;
            }
        }
        if(!pass) cout<<"zero projection at "<<q<<", direct levels passed: "<<direct(q)<<'\n';
    }
    for(int i:{1,0}) cout<<"q = "<<2*i+1<<" mod 4: "<<found[i]<<" / "<<tested[i]<<", maximum first witness "<<worst[i]<<'\n';
    cout<<"D = 1 included: "<<powers<<'\n';
}
