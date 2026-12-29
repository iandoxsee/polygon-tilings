// Build with g++ -O3 -std=c++17 return_grid.cpp; needs about 130 MiB.
#ifdef NDEBUG
#error Enable assertions for this certificate.
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using M=uint32_t;
constexpr int Z=144, B=12;
int floorq(int a,int b){if(b<0)a=-a,b=-b;return a/b-(a%b<0);}
int rem(int a,int b){return a-b*floorq(a,b);}
struct Fraction{
 int n,d;
 bool operator<(const Fraction&y)const{return n*y.d<d*y.n;}
};
struct Line{
 int a,b;
 bool operator<(const Line& y)const{return tie(a,b)<tie(y.a,y.b);}
};
struct Mask{
 M z[Z]={},b[B]={};
 void add(const Mask& v){
  for(int i=0;i<Z;++i)z[i]^=v.z[i];
  for(int i=0;i<B;++i)b[i]^=v.b[i];
 }
};
map<Line,Mask> chart;
M goal;
int R;
int dim;
M basis(int t){
 return t%dim==0?(((M(1)<<dim)-1)<<(t/dim*dim))^(M(1)<<t):M(1)<<t;
}
void test(int i,int u,int v){
 int c=0;
 while((u+c*R)%(2*v))++c;
 int P=R+24;
 int t=rem((u+c*P)/v,P);
 if(2*t>P)goal^=basis(i);
 if((P-t)%2)goal^=basis(i+dim);
 for(int T=1;T<=2;++T)for(int h=0;h<=1;++h){
  M bit=(h==0&&T==1)?basis(i):basis(i+dim);
  for(int k=-abs(u);k<=2*v+abs(u);++k){
   auto count=[&](int n){
    n=rem(n,2*v);
    int z=0;
    for(int j=1;j<=n;++j)if((k+c*T*j)%v==0)z^=1;
    return z;
   };
   Line l={12*k/(T*v),0},r={l.a,-12*u/v};
   if(h)r={l.a+r.b/2,0}; // Endpoint X = 1/2.
   swap(l,r);
   auto& x=chart[l];auto& y=chart[r];
   for(int j=0;j<B;j++)if(count(h?(R-1)/2:j))x.b[j]^=bit;
   for(int j=0;j<Z;j++){
     int b=floorq(24*k*R-T*v*(2*j+1),24*T*u);
     if(count(b)){x.z[j]^=bit;y.z[j]^=bit;}
   }
  }
 }
}
// Direct sum of (1) at theta = (2*d+1)/(4*p).
M direct(int p,int b,int d,const vector<int>&ts){
 M out=0;
 for(int i=0;i<dim;i++){
   auto L=[&](int T,int A){
     int z=0;
     for(int j=1;j<=A;j++)z^=floorq(T*(4*ts[i]*j+2*d+1),4*p)&1;
     return z;
   };
   if(L(1,b))out^=basis(i);
   if(L(2,b)^L(2,(p-1)/2)^L(1,(p-1)/2))out^=basis(dim+i);
 }
 return out;
}
void small(){
 dim=4;
 vector<int> ts={2,4,6,8};
 M g=0;
 for(int i=0;i<dim;i++){
  if(ts[i]%5>2)g^=basis(i);
  if(ts[i]%5%2)g^=basis(dim+i);
 }
 for(int b=0;b<=2;b++){
   set<M> seen;
   for(int d=0;d<10;d++)seen.insert(direct(5,b,d,ts));
   for(auto a:seen)assert(!seen.count(a^g));
 }
 cout<<"p = 5 passed"<<endl;
}
// Compare differences across shifts; the chart drops fixed constants.
void sample(const vector<pair<int,int>>&ts){
 int p=24+R;
 vector<int> t;
 for(auto [u,v]:ts){
  int x=0;
  while((x*v-u)%p)x+=2;
  t.push_back(x);
 }
 for(int b=0;b<=p/2;++b){
   M initial=0;
   for(int d=0;d<2*p;++d){
     Mask a;
     for(auto&[l,w]:chart)
       if(p*l.a+b*l.b<3*(2*d+1))a.add(w);
     M both=a.b[b%B]^a.z[(3*(2*d+1))%Z]^direct(p,b,d,t);
     if(!d)initial=both;
     assert(initial==both);
   }
 }
}

int main(){
 small();
 vector<pair<int,int>>ts;
 for(int v=1;v<=3;v++)for(int u=-3;u<=3;u++)if(u && gcd(u,v)==1)ts.emplace_back(u,v);
 dim=ts.size();
 for(R=1;R<24;R+=2)if(R%3){
  chart.clear();goal=0;
  for(int i=0;i<dim;i++)test(i,ts[i].first,ts[i].second);
  sample(ts);
  chart[{0,0}];chart[{12,0}];
  set<Fraction> xs={{0,1},{1,2}};
  for(auto& [l,_]:chart)for(auto& [r,_2]:chart){
    int a=l.a-r.a,b=r.b-l.b;
    if(a>0 && 2*a<b)xs.insert({a,b});
  }
  assert(xs.size()==55 && dim==14);
  vector<uint16_t>used(1<<26,0);
  long long hits=0;
  int cells=0;
  for(auto it=xs.begin();next(it)!=xs.end();++it){
   auto f=*it,g=*next(it);int n=f.n+g.n,d=f.d+g.d;
   map<int,Mask>events;
   for(auto& [l,m]:chart)events[d*l.a+n*l.b].add(m);
   vector<Mask> states;
   Mask a;
   for(auto&[h,m]:events){
    a.add(m);
    if(h>=0 && h<12*d)states.push_back(a);
   }
   for(int b=0;b<B;++b){
     ++cells;
     for(auto&v:states)for(auto z:v.z){
       auto compact=[&](M j){return ((j>>1)&((1<<(dim-1))-1))|((j>>(dim+1))<<(dim-1));};
       M w=compact(z^v.b[b]),gg=compact(goal);
       if(used[w^gg]==cells){
         if(hits<3)cout<<"hit "<<R<<" "<<n<<"/"<<d<<" b "<<b<<" "<<w<<"\n";
         ++hits;
       }
       used[w]=cells;
     }
   }
  }
  assert(hits==0 && cells==648);
  cout<<"R "<<R<<" x "<<xs.size()<<" cells "<<cells<<" hits "<<hits<<endl;
 }
}
