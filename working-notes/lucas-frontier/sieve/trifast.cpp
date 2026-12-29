#include<bits/stdc++.h>
using namespace std;
using W=uint64_t;
using ll=int64_t;
constexpr int L=60, R=2*L, m=3,Rm=R*m;
int inv(ll x,int a){for(int y=0;y<a;y++)if((x*y-1)%a==0)return y;abort();}
struct Test{int a,b; W bit;};
vector<Test> makeTests(){
 vector<Test> v;
 for(int a=1;a<=L;a++)for(int b=1;b<=L;b++)if(L%a==0&&L%b==0&&gcd(a,b)==1)v.push_back({a,b,0});
 assert(v.size()<=64);
 for(size_t i=0;i<v.size();i++)v[i].bit=i?W(1)<<i:(W(1)<<v.size())-2;
 return v;
}
const auto tests=makeTests();
struct Lookup{
 unordered_set<W> vals;
 W filter[16384]{};
 unsigned key(W w)const{return (w*0x9e3779b97f4a7c15ULL)>>44;}
 void add(W w){vals.insert(w);int j=key(w);filter[j/64]|=1ULL<<(j%64);}
 bool has(W w)const{int j=key(w);return ((filter[j/64]>>(j%64))&1)&&vals.count(w);}
};
template<bool store>
bool run(ll q,int c,Lookup &table,W extra=0){
 const int u=store?1:c;
 const int v=store?m:1;
 array<W,Rm> signs;
 signs.fill(1);
 struct Toggle{int a,b,k;W bit;};
 vector<Toggle> changes[L];
 for(auto [a,b,bit]:tests){
  b*=v;
  int k=ll(b-u*a)*inv(q,2*b)%(2*b);if(k<0)k+=2*b;
  for(int j=0;j<Rm;j++)if((k*j/b)&1)signs[j]^=bit;
  for(int s=0;s<L;s+=L/a)changes[s].push_back({a,b,k,bit});
 }
 int blocks=L*u*m/2, start=0;
 W w=0;
 for(int s=0;s<blocks;s++){
  if(s)for(auto [a,b,k,bit]:changes[s%L]){
   int z=s*a/L;
   int d=gcd(k,b);
   if(z%d)continue;
   int gap=b/d;
   int j=ll((gap-z/d%gap)%gap)*inv(k/d,gap)%gap;
   for(;j<Rm;j+=gap)signs[j]^=bit;
  }
  int end=(q*(s+1)-1)/(L*u);
  if(start==q-1){start++;assert((signs[q%Rm]&~1ULL)==0);}
  assert(end-start>=Rm);
  W at=w,next=w;
  int rem=(end-start)%Rm;
  for(int i=1, j=start%Rm;i<=Rm;i++){
   if(++j==Rm)j=0;
   if(j%m){
    at^=signs[j];
    if constexpr(store)table.add(at);
    else if(table.has(at^extra))return true;
   }
   if(i==rem)next=at;
  }
  assert(at==w);w=next;start=end;
 }
 assert(start==m*q/2);
 return false;
}
W target(ll q){
 W out=(q%4==1);
 for(auto [a,b,bit]:tests){
  int x=a*b, neg=0;
  for(int f:{2,3,5}){
   int e=f==2?(q%8==3||q%8==5):f==3?(q%12==5||q%12==7):(q%5==2||q%5==3);
   while(x%f==0){x/=f;neg^=e;}
  }
  int t=(a-b*inv(q,a)%a)%a;
  if((2*t>=a)^neg)out^=bit;
 }
 return out;
}
int main(int argc,char**argv){
 int maxcase=argc>1?atoi(argv[1]):1000000;
 int total=0,bad=0;
 vector<array<int,3>>cases;
 for(int e:{-1,1})for(int c=2;c<R;c+=4)for(int p=1;p<R;p+=2){
  int q=m*c*p+e;
  if(gcd(q,L)>1||p%3==0)continue;
  if(e==1&&(p%4!=3||c%8!=2))continue;
  cases.push_back({e,c,p});
 }
 cerr<<"classes "<<cases.size()<<endl;
 mt19937 random(423);
 shuffle(cases.begin(),cases.end(),random);
 #pragma omp parallel for schedule(dynamic) reduction(+:total,bad)
 for(int z=0;z<min(maxcase,int(cases.size()));z++){
  auto [e,c,p]=cases[z];
  ll q=ll(m)*(L*R+c)*(L*R+p)+e;
  Lookup table;
  run<true>(q,L*R+c,table);
  total++;
  if(run<false>(q,L*R+c,table,target(q))){
   bad++;
   #pragma omp critical
   cout<<"bad "<<e<<" "<<c<<" "<<p<<endl;
  }
 }
 cerr<<"total "<<total<<" bad "<<bad<<endl;
}
