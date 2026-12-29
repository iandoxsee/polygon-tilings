// Alternative calculation on a subset of classes. Sweep crossing heights
// for every possible endpoint residue, without scanning positions of a prefix.
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>
using namespace std;
using ll=long long;
using W=unsigned long long;
int inv(int x,int m){
 if(m==1)return 0;
 x=(x%m+m)%m;
 for(int i=1;i<m;i++)if((ll)i*x%m==1)return i;
 abort();
}
using Pair=pair<int,int>;
vector<Pair> tests(int L){
 vector<Pair>v;
 for(int a=1;a<=L;a++)if(L%a==0)for(int b=1;b<=L;b++)if(L%b==0&&gcd(a,b)==1)v.emplace_back(a,b);
 assert(v.size()<=64);return v;
}
ll divf(ll a,ll b){return a>=0?a/b:-((-a+b-1)/b);}
struct Grid{
 int L,c,R; ll q;
 vector<W> base,delta;
 vector<Pair> T;
 Grid(int l,int step,ll prime,vector<Pair> ts):L(l),c(step),R(2*l),q(prime),base(R),delta(size_t(c*L/2)*R),T(ts){
  for(int n=0;n<int(T.size());n++){
   auto [a,b]=T[n];
   bool id=a==1&&b==1;
   // Reduce step*a/b. Each height i adds a single class y modulo b.
   int d=gcd(b,c);a=a*(c/d);b/=d;
   int u=(ll)(b-a)*inv(q%(2*b),2*b)%(2*b);if(u<0)u+=2*b;
   W bit=id?((~W(0)>>(64-T.size()))^1):(W(1)<<n);
   int t=0;
   for(int j=1;j<R;j++){t^=(u*j/b)&1;if(t)base[j]^=bit;}
   int stride=c*L/a;
   int mult=(q%b)*inv(a,b)%b;
   for(int i=1;2*i<a;i++){
    int y=(i*mult)%b;
    // Positions in class y, above i*q/a and through endpoint j.
    ll sub=divf(i*q-ll(a)*y,ll(a)*b);
    auto line=&delta[i*stride*R];
    for(int j=0;j<R;j++)if((divf(j-y,b)-sub)&1)line[j]^=bit;
   }
  }
  for(int j=0;j<R;j++)if(j%2)base[j]^=1;
 }
 void next(int i){auto line=&delta[i*R];for(int j=0;j<R;j++)base[j]^=line[j];}
 W target(){
  W z=1;
  for(int i=0;i<int(T.size());i++){
   auto [a,b]=T[i];
   if(2*((ll)(a-b%a)*inv(q%a,a)%a)>=a)z^=W(1)<<i;
  }
  return z;
 }
};
bool ok(int L,int c,int p,int e){
 auto T=tests(L);
 c+=2*L*L;
 // The crossing expression only uses p modulo 2L.
 ll q=ll(c)*p+e;
 if(q<=2*L)q+=ll(c)*2*L;
 Grid A(L,1,q,T);
 unordered_set<W> X;
 W J=A.target();
 for(int i=0;i<L/2;i++){
  A.next(i);
  for(W x:A.base)X.insert(x^J);
 }
 W H=A.base[(q/2)%(2*L)];
 Grid B(L,c,q,T);
 for(int i=0;i<c*L/2;i++){
  B.next(i);
  for(W x:B.base)if(X.count(x^H))return false;
 }
 return true;
}
int main(){
 int L=60;int total=0,bad=0;

 #pragma omp parallel for collapse(3) reduction(+:total,bad) schedule(dynamic)
 for(int e=-1;e<=1;e+=2)for(int c=2;c<2*L;c+=4)for(int p=1;p<2*L;p+=2)if(gcd(p,L)==1&&gcd(p*c+e,L)==1){
  if(e==1&&(p*c+e)%8!=3)continue;
  total++;
  if(!ok(L,c,p,e)){
   #pragma omp critical
   cout<<c<<" "<<p<<" "<<e<<endl;
   bad++;
  }
 }
 assert(total==768 && bad==0);
 cout<<"L "<<L<<" tests "<<tests(L).size()<<" total "<<total<<" bad "<<bad<<endl;
}
