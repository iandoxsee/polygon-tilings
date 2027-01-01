#include <bits/stdc++.h>
using namespace std;
using ll=long long;
ll L;
ll mul(ll a,ll b){return a*b%L;}
ll add(ll a,ll b){return (a+b+L)%L;}
bool prime(int l){for(int i=2;i*i<=l;++i)if(!(l%i))return false;return l>=2;}
ll powmod(ll a,ll e){ll v=1;for(;e;e/=2){if(e%2)v=mul(v,a);a=mul(a,a);}return v;}
ll D;
struct F {
 ll x,y;
 F operator*(F b){return F{add(mul(x,b.x),mul(D,mul(y,b.y))),add(mul(x,b.y),mul(y,b.x))};}
 F pow(ll e){auto v=F{1,0},a=*this;for(;e;e/=2){if(e%2)v=v*a;a=a*a;}return v;}
};
// Cross-check using norms to a proper subfield, not cyclotomic polynomials.
int rank2(vector<bitset<520>> v) {
 vector<bitset<520>> piv(520);
 int r=0;
 for(auto w:v) for(int i=0;i<520;i++) if(w[i]){
   if(piv[i].none()){piv[i]=w;r++;break;}
   w^=piv[i];
 }
 return r;
}
int main() {
 for(auto [p,h,defect]:vector<tuple<int,int,int>>{{337,3,6},{1009,9,8},{1021,3,8}}) {
  int d=p/2;
  // Partition trace indices into cosets independently of the generator choice.
  vector<int> H;
  for(int i=1;i<=d;i++) {
   int t=1;
   for(int j=0;j<h;j++) t=t*i%p;
   if(t==1||t==p-1)H.push_back(i);
  }
  assert((int)H.size()==h);
  vector<vector<int>> blocks;
  set<int> seen;
  for(int i=1;i<=d;i++) if(!seen.count(i)){
   vector<int> u;
   for(int j:H) {int s=i*j%p;s=min(s,p-s);u.push_back(s-1);seen.insert(s);}
   blocks.push_back(u);
  }
  assert((int)blocks.size()==d/h);
  vector<bitset<520>> full(1),sub(1);
  full[0].set();sub[0].set();
  for(int i=d;i<520;i++)full[0].reset(i);
  for(int i=d/h;i<520;i++)sub[0].reset(i);
  for(int j=3;j<p;j+=2){
   bitset<520> u,v;
   for(int i=0;i<d;i++)u[i]=((i+1)*j/p)%2;
   for(int i=0;i<d/h;i++)for(int k:blocks[i])v[i]=v[i]^u[k];
   full.push_back(u);sub.push_back(v);
  }
  assert(rank2(full)==d-defect&&rank2(sub)==d/h);
  for(int c:{1,-1}){
   set<int> signs;
   for(auto &I:blocks){
    int b=0;
    for(int k:I)b ^= c==1 ? 3*(k+1)>p : 6*(k+1)<p;
    signs.insert(b);
   }
   assert(signs.size()==2);
  }
  cout<<"p "<<p<<" full rank "<<d-defect<<"/"<<d<<" norm rank "<<d/h<<"/"<<d/h<<", direct primes";
  int count=0;
  for(int l=3;count<4;l+=2){
   if((l%p!=1&&l%p!=p-1)||!prime(l))continue;
   L=l;D=2;while(powmod(D,(L-1)/2)!=L-1)D++;
   F z{1,0};
   for(int t=1;z.x==1&&z.y==0;t++){
    if(l%p==1)z=F{powmod(t,(l-1)/p),0};
    else z=F{t,1}.pow((L*L-1)/p);
   }
   auto unit=z.pow(p);assert(unit.x==1&&unit.y==0);
   vector<int> T;
   for(int i=1;i<=d;i++){
    auto a=z.pow(i),b=z.pow(p-i);
    assert(add(a.y,b.y)==0);T.push_back(add(a.x,b.x));
   }
   vector<int> chi(l,-1);chi[0]=0;
   for(ll x=1;x<=L/2;x++)chi[x*x%L]=1;
   for(int c:{0,1,-1}){
    vector<int> v;
    for(int t:T)v.push_back(c?chi[(c-t+l)%l]:1);
    vector<int> sols;
    for(int x=0;x<l;x++){
     int s=0;bool ok=true;
     for(auto &I:blocks){
      int e=1;
      for(int j:I){
       int a=x-T[j];if(a<0)a+=l;
       e*=chi[a]*v[j];
      }
      if(s*e==-1){ok=false;break;}
      if(e)s=e;
     }
     if(ok)sols.push_back(x);
    }
    if(c==0){assert(sols.size()==2&&sols[0]==2&&sols[1]==l-2);}
    else assert(sols.size()==1&&sols[0]==(c+l)%l);
   }
   count++;cout<<" "<<l;
  }
  cout<<endl;
 }
}
