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
int main(){
 for(int p:{73,89,127,257}){
  int d=p/2;
  vector<bitset<160>> cols(d);
  for(int j=1;j<=d;j++)for(int i=0;i<=d;i++){
   int r=j*(2*i+1)%(2*p);
   cols[j-1].set(i,i==0||r>p);
  }
  for(int j=0;j<d;j++){
   int c=0;while(c<=d&&!cols[j][c])c++;
   assert(c<=d);
   for(int k=j+1;k<d;k++)if(cols[k][c])cols[k]^=cols[j];
  }
  int f=1;for(int r=2;r!=1&&r!=p-1;r=r*2%p) f++;
  cout<<p<<" "<<d/f;
  for(int l=3;l<250000;l+=2){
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
     for(int j=0;j<d;j++){
      int a=x-T[j];if(a<0)a+=l;
      int e=chi[a]*v[j];
      if(s*e==-1){ok=false;break;}
      if(e)s=e;
     }
     if(ok)sols.push_back(x);
    }
    if(c==0){assert(sols.size()==2&&sols[0]==2&&sols[1]==l-2);}
    else assert(sols.size()==1&&sols[0]==(c+l)%l);
   }
   cout<<" "<<l;
  }
  cout<<endl;
 }
}
