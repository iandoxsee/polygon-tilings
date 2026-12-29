// Exact rejection by selected coordinates. A collision is left unresolved.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <cstdlib>
using namespace std;
using W=uint64_t;
int inv(int a,int b){
 int u=1,v=0,m=b;
 while(b){int t=a/b;a-=t*b;swap(a,b);u-=t*v;swap(u,v);}
 return (u%m+m)%m;
}
int power(int a,int b,int q){
 int x=1;
 for(;b;b/=2,a=a*a%q)if(b&1)x=x*a%q;
 return x;
}
struct Masks{
 vector<W> key;vector<int> tag;int cycle=0,mask;
 Masks(int n){
  int s=1;while(s<4*n)s*=2;
  key.resize(s);tag.resize(s);mask=s-1;
 }
 int locate(W k){
  int i=((k*0x9e3779b97f4a7c15ULL)>>32)&mask;
  while(tag[i]==cycle && key[i]!=k)i=(i+1)&mask;
  return i;
 }
 void put(W k){
  int i=locate(k);tag[i]=cycle;key[i]=k;
 }
 bool has(W k){return tag[locate(k)]==cycle;}
};
void verify(int m){
 int q=0,h=0;
 vector<int> vs={m};
 for(int u=m,p=2;u>1;p++){
  if(u%p)continue;
  int j=vs.size();for(int i=0;i<j;i++)vs.push_back(vs[i]/p);
  q=p;h=m;
  do{u/=p;h/=p;}while(u%p==0);
 }

 bool hom=h>1;
 bool dbl=m%4!=2;
 vector<int> X,U;
 for(int j=1;j<m;j++){
    if(gcd(m,j)!=1)continue;
    if(2*j<m)X.push_back(j);
    if(j%2)U.push_back(j);
    if((j+m)%2)U.push_back(j+m);
 }
 auto bit=[&](int x){
    int s=0;
    for(int v:vs)if(v>1){
      s^=(2*inv(x%v,v)>v);
      if(v==2)s^=(x/2)%2;
    }
    return s;
 };
 // If h>1 and h|q+-1 the unknown vector is constant on
 // each class mod 2h. Test differences within each class.
 vector<int> a,b,base(2*h);
 for(int r:U){
   if(h>1 && (q%h==1 || q%h==h-1)){
      int &u=base[r%(2*h)];
      if(!u)u=r;
      else {a.push_back(r);b.push_back(u);}
   } else {a.push_back(r);b.push_back(1);}
 }
 if(a.empty()){cout<<m<<" no tests\n";return;}
 W seed=m;
 for(int j=int(a.size())-1;j>0;--j){seed=seed*6364136223846793005ULL+1;int i=(seed>>32)%(j+1);swap(a[i],a[j]);swap(b[i],b[j]);}
 vector<W> delta(2*m);
 W goal=0,leg=0;
 for(int i=0;i<min(64,int(a.size()));i++){
    int j= int(a.size())<=64?i:(i*a.size())/64;
    int r=a[j],s=b[j];
    goal|=W(bit(r)^bit(s))<<i;
    if(h==1 && q!=2)leg|=W(power(r,q/2,q)!=1)<<i;
    for(int u=1;u<2*m;u++)delta[u]|=W((r*u/m^s*u/m)&1)<<i;
 }
 Masks table(X.size()+2);table.cycle++;
 W row=0;table.put(goal);table.put(goal^leg);
 for(int j:X){
    row^=delta[j];
    if(hom && row==0 && j!=X.back()){
       cout<<m<<" H "<<j<<endl;hom=false;
    }
    table.put(row^goal);table.put(row^goal^leg);
 }
 if(!dbl)return;
 if(table.has(0)){cout<<m<<" D empty"<<endl;return;}
 // Search s up to sign modulo m. The m-shift cancels, by oddness.
 for(int s:U){
    if((s%m)*2>=m)continue;
    W z=0;
    for(int j:X){
        z^=delta[s*j%(2*m)];
        if(table.has(z)){cout<<m<<" D "<<s<<" "<<j<<endl;return;}
    }
 }
}
int main(int argc,char**argv){
 int lo=argc>1?atoi(argv[1]):3,hi=argc>2?atoi(argv[2]):3000;
 if(lo<3 || hi>10000 || lo>hi)return 1;
 for(int m=lo;m<=hi;m++)verify(m);
 cout<<"through "<<hi<<" from "<<lo<<endl;
}
