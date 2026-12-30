// Exact comparisons, refining partitions in batches of 64 rows.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using U = uint64_t;
int main(int argc, char**argv) {
 int stop=argc==1?15001:stoi(argv[1]);
 if(stop<15 || stop>500000) return 2;
 unsigned long long cases=0,total=0,pairs=0, extras=0;
 int high=0,at=0;
 for(int n=15;n<=stop;n+=2){
  int a=n,m=n;
  for(int p=3;p<=a;p+=2)if(a%p==0){
   m=n;
   do {m/=p; a/=p;} while(a%p==0);
  }
  if(m==1) continue;
  vector<int> v;
  for(int x=1;x<=n/2;x++)if(gcd(x,n)==1)v.push_back(x);
  int d=v.size();
  ++cases; total+=d; pairs+=U(d)*(d-1)/2;
  // Compare multipliers b,b+m. Discard the full prefix.
  vector<pair<U,int>> z(d);
  vector<int> cl(d);
  int groups=1, used=0, k=1;
  while(k<(n-m)/3) k*=2;
  while(gcd(k,n-m)!=1)++k;
  for(int block=0;block<n-1-m && groups<d;block+=64){
   for(int i=0;i<d;i++)z[i]={0,i};
   for(int j=0;j<64 && block+j<n-1-m;j++){
    int r=block+j+1;
    int b=U(k)*r%(n-m),u=b+m;
    U bit=0;
    for(int i=0;i<d;i++){
     int x=v[i];
     int s=U(x)*b%n,t=U(x)*u%n;
     bit^=U((min(s,n-s)^min(t,n-t))&1)<<j;
     if(i+1<d)z[i+1].first^=bit;
    }
    if(bit) return 3;
    used++;
   }
   sort(z.begin(),z.end(),[&](auto x,auto y){
    if(cl[x.second]!=cl[y.second])return cl[x.second]<cl[y.second];
    return x.first<y.first;
   });
   vector<int> nc(d);
   groups=1;
   for(int i=1;i<d;i++){
    if(cl[z[i-1].second]!=cl[z[i].second]||z[i-1].first!=z[i].first)++groups;
    nc[z[i].second]=groups-1;
   }
   cl.swap(nc);
  }
  if(used>high)high=used,at=n;
  if(groups!=d) {
   ++extras;
   cout<<"Collision at "<<n<<" size "<<d<<" classes "<<groups<<'\n';
  }
 }
 cout<<"Through "<<stop<<" conductors "<<cases<<" cells "<<total<<" comparisons "<<pairs<<" collisions (conductors) "<<extras<<" max rows "<<high<<" first at "<<at<<"\n";
 return extras?1:0;
}
