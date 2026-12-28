// g++ -O3 -std=c++17 -Wall -Wextra threshold.cpp -lgmpxx -lgmp -o threshold
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <gmpxx.h>
using namespace std;
constexpr int lo=13, hi=140;
using Mask=array<uint64_t,8>;
struct Table {int l; vector<Mask> keep;};
vector<int> primes,proper[hi+1];
int old[hi+1];
Table table(int l){
  Table T{l,vector<Mask>(l*l)};
  vector<int> inv(l),sq(l);
  for(int i=1;i<l;++i){
    sq[i*i%l]=1;
    inv[i]=i==1?1:l-l/i*inv[l%i]%l;
  }
  for(int P=0;P<l;P++) for(int Q=0;Q<l;Q++){
    Mask &out=T.keep[P*l+Q];
    int U[hi+1]={0,1}, A[hi+1]={0,1};
    for(int n=2;n<=hi;n++){
      U[n]=((P*U[n-1]-Q*U[n-2])%l+l)%l;
      int a=U[n];
      // Zero is a wildcard whenever division could be ambiguous.
      for(int d:proper[n]) a=a*inv[A[d]]%l;
      A[n]=a;
      if(n<lo)continue;
      int k=n-lo;
      for(int j=0;j<(old[n]?4:2);j++){
        int b=(j<2?1:old[n])*(j%2?l-1:1)%l;
        if(!a || sq[a*b%l])out[4*(k/64)+j]|=uint64_t(1)<<(k%64);
      }
    }
  }
  return T;
}
bool failure(int P,int Q,int n){
  mpz_class U[hi+1]; U[1]=1;
  for(int i=2;i<=n;i++)U[i]=P*U[i-1]-Q*U[i-2];
  mpz_class b=mpz_class(P)*P-4*mpz_class(Q), a=abs(U[n]);
  assert(a!=0);
  for(int i=2;i<n;i++)b*=U[i];
  while(true){
    mpz_class g=gcd(a,b);
    if(g==1)break;
    a/=g;
  }
  if(!mpz_perfect_square_p(a.get_mpz_t()))return false;
  cout<<"n="<<n<<" P="<<P<<" Q="<<Q<<" new="<<a<<'\n';
  return true;
}
int main(int argc,char **argv){
  int B=argc==2?stoi(argv[1]):5000;
  assert(B>=1 && B<=1000000);
  for(int p=2;p<=179;p++){
    bool ok=true;
    for(int r:primes)if(p%r==0)ok=false;
    if(!ok)continue;
    primes.push_back(p);
    for(int n=p;n<=hi;n+=p){
      int e=n;
      do{e/=p;}while(e%p==0);
      if(n>=lo && ((p+1)%e==0 || (p-1)%e==0)){
        assert(!old[n]); old[n]=p;
      }
    }
  }
  for(int d=2;d<=hi;d++)for(int n=2*d;n<=hi;n+=d)proper[n].push_back(d);
  vector<Table> tables;
  for(int l:primes)if(l>=5)tables.push_back(table(l));
  uint64_t pairs=0, checks=0, fails=0;
  for(int p=1;p<=B;p++)for(int q=-B;q<=B;q++){
    if(!q || gcd(p,q)!=1)continue;
    int64_t w=int64_t(p)*p;
    if(w==q || w==2*q || w==3*q || w==4*q)continue;
    ++pairs;
    Mask mask; mask.fill(UINT64_MAX);
    for(auto &T:tables){
      int l=T.l;
      auto &r=T.keep[p%l*l+(q%l+l)%l];
      uint64_t any=0;
      for(int i=0;i<8;i++)any|=(mask[i]&=r[i]);
      if(!any)break;
    }
    for(int i:{0,4}){
      uint64_t candidates=mask[i]|mask[i+1]|mask[i+2]|mask[i+3];
      while(candidates){
        int n=lo+16*i+__builtin_ctzll(candidates);
        ++checks; fails+=failure(p,q,n);
        candidates&=candidates-1;
      }
    }
  }
  cout<<"B="<<B<<" pairs="<<pairs<<" tests="<<128*pairs<<" survivors="<<checks<<" failures="<<fails<<'\n';
}
