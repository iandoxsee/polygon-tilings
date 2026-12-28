#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using I=long long;
using A=vector<I>;
struct dataK{
  int k;
  map<int,int> fac;
  vector<A> F,B;
  vector<int> J;
  dataK(int k):k(k),F(k,A(k)),B(k,A(k)),J(k){}
};
int e(int n){return n%8==3 || n%8==5;}
int mod(int x,int k){return (x%k+k)%k;}
int saw(int x,int k){return x%k?2*(x%k)-k:0;}
map<int,int> fac(int v){
  map<int,int> ps;
  for(int i=2;i<=v;++i)if(v%i==0){
    int x=1;while(v%i==0)x*=i,v/=i; ps[i]=x;
  }
  return ps;
}
int inv(int a,int n){for(int i=1;i<n;i++)if(a*i%n==1)return i;assert(false);return -1;}
map<int,dataK> levels;
I countk=0,total=0,moves=0,interval=0,tripleA=0,tripleB=0,mob=0;
void check(int k){
  auto ps=fac(k);
  if(ps.size()<2)return;
  levels.emplace(k,k);
  auto& data=levels.at(k);
  auto& F=data.F; auto& B=data.B; auto& J=data.J;
  map<int,int> terms={{1,1}};
  for(auto [p,v]:ps){
    auto old=terms;for(auto [d,s]:old)terms[d*p]=-s;
  }
  for(auto [w,s]:terms){
    int v=k/w;
    vector<vector<int>> S(v,vector<int>(v)),D=S;
    for(int i=0;i<v;i++)for(int x=0;x<v;x++){
      S[i][x]=saw(i*x,v);
      D[i][x]=S[i][x]-saw(2*i*x,v);
    }
    vector<A> M(v,A(v));
    for(int i=0;i<v;i++)for(int j=0;j<v;j++){
      I y=inner_product(S[i].begin(),S[i].end(),D[j].begin(),0LL);
      M[i][j]=y;
      if(gcd(gcd(i,j),v)==1){
        assert(y%4==0 && ((y/4)&1)==e(v/gcd(i*j,v)));mob++;
      }
    }
    for(int c=0;c<k;c++)for(int d=0;d<k;d++){
      I y=M[c%v][d%v]*s*w;
      F[c][d]+=y;B[c][d]+=y*w;
    }
  }
  auto bit=[&](int c,int d){return (F[mod(c,k)][mod(d,k)]/8)&1;};
  assert(F[1][1]%16==0);
  for(int c=0;c<k;c++)for(int d=0;d<k;d++)if(gcd(gcd(c,d),k)==1){
    total++;
    assert(F[c][d]%8==0 && B[c][d]%8==0);
    int corr=0;
    if(ps.size()==2){
      for(auto [p,P]:ps) for(auto [r,R]:ps) if(r!=p) corr+=e(p)*(r%4==3)*(c*d%P!=0);
    }
    assert(((F[c][d]-B[c][d])/8-corr)%2==0);
    assert(F[d][c]==-F[2*c%k][d]);
    assert(F[mod(-c,k)][d]==-F[c][d]);
    int z=mod(c-d,k);
    assert((bit(c,d)^bit(d,c)^bit(z,d)^bit(z,c))==0);
    if(c&&d&&z)assert(F[c][d]+F[d][c]+F[z][d]-F[z][c]==0);
    for(auto [p,P]:ps)if(p==P && d%p==0){
      int L=k/p,cp=(p*inv(p,L)*c)%k;
      int D=d/p;
      if(D%p==0)D+=L;
      assert(gcd(D,p)==1 && cp%p==0 && cp%L==c%L);
      assert(B[c][d]==-B[cp][D]);
      assert(bit(c,d)==bit(cp,D));moves++;
    }
  }
  int K=0;
  for(int i=k/6+1;i<=k/2;i++)if(gcd(i,k)==1)K+=2*i-k;
  assert(K%2==0);
  if(k%3 || k%9==0)assert(K%4==0);
  for(int c=1;c<k;c++){
    int x=c%2?c:c+k;
    int a=0;
    for(int i=k/6+1;i<=k/2;i++)if(gcd(i,k)==1){
      J[c]^=x*i/k%2;
      a+=saw(x*i,k);
    }
    if(gcd(gcd(c,3),k)==1){
      assert(B[c][3]-3*B[c][1]==4LL*k*a);
      assert((((B[c][3]-3*B[c][1])/8-J[c]-K/2)&1)==0);
      interval++;
    }
  }
  if(k%3==0&&levels.count(k/3)){
    dataK& m=levels.at(k/3);
    for(int c=0;c<k;c++)if(c%3){
      int t=c%(k/3);
      if(k%9==0){
        assert((m.F[t][1]/8&1)==bit(c,3));
        assert(J[c]==(bit(c,1)^bit(c,3)));
        tripleB++;
      } else {
        assert(m.J[t]==bit(c,3));
        tripleA++;
      }
    }
  }
  countk++;
}
int main(){
  for(int k=15;k<=315;k+=2)check(k);
  for(int k:{345,385,405,495,525,567,675,735,945,1155})check(k);
  cout<<"levels "<<countk<<" primitive pairs "<<total<<" divisors "<<mob<<" moves "<<moves<<" interval "<<interval<<" adjoined "<<tripleA<<" paired "<<tripleB<<endl;
}
