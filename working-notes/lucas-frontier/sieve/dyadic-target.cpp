// Empty intersection with the twice-odd target. All exclusions use exact rows.
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <string>
using namespace std;
int inv(int a,int d){
 int u=1,v=0,b=d;
 while(b){int k=a/b;int t=a-k*b;a=b;b=t;t=u-k*v;u=v;v=t;}
 return a==1?(u%d+d)%d:0;
}
int bit(int a,int d){return min(a,d-a)&1;}
int main(int argc,char**argv){
 int end=argc==1?15001:stoi(argv[1]); if(end<21||end>50000)return 2;
 int ntests=0,hi=0;long long cells=0;
 for(int n=21;n<=end;n+=2){
  int a=n,q=1,rad=1;
  vector<int> divs{1};
  for(int p=3;p<=a;p+=2)if(a%p==0){
   q=p; rad*=p; do { a/=p; } while(a%p==0);
   int k=divs.size();for(int i=0;i<k;i++)divs.push_back(divs[i]*p);
  }
  if(divs.size()<=2)continue;
  ++ntests;
  // Enumerate h|n with n/h squarefree.
  for(int& h:divs)h*=n/rad;
  int m=n;
  while(m%q==0)m/=q;
  vector<int> v;
  for(int j=1;j<=n/2;j++)if(gcd(j,n)==1)v.push_back(j);
  int d=v.size(); cells+=d;
  vector<bool> live(d,true);
  int left=d,step=(n-m)*37/101+1;
  while(gcd(step,n-m)!=1)++step;
  auto delta=[&](int r){
   int z=0;
   for(int h:divs) if(h>1) z^=bit(inv(r%h,h),h);
   return z;
  };
  for(int i=1;i<n-m && left;i++){
   int r=int(int64_t(i)*step%(n-m)),s=r+m;
   int b=delta(r)^delta(s);
   for(int j=0;j<d;j++){
    if(b && live[j]){live[j]=false;--left;}
    b^=bit((int64_t(r)*v[j])%n,n)^bit((int64_t(s)*v[j])%n,n);
   }
   hi=max(hi,i);
  }
  if(left){cout<<"survivors "<<n<<" "<<left<<"\n";return 1;}
 }
 cout<<"Through "<<end<<" mixed odd conductors above 15: "<<ntests<<" cells "<<cells<<" none remain, max rows "<<hi<<"\n";
}
