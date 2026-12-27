// Exact count via a layer at a time, with equality checked on both words.
#include <bits/stdc++.h>
using namespace std;
using U=unsigned __int128;
using V=uint64_t;
struct Key{V lo,hi,val;};
struct Table{
 vector<Key> a;vector<uint32_t> slots;
 void clear(size_t guess){
   a.clear();
   size_t n=64;
   while(n<guess*2)n*=2;
   slots.assign(n,0);
   if(a.capacity()<guess)a.reserve(guess+guess/4);
 }
 void add(U k,V v){
   V lo=k,hi=k>>64;
   V x=lo+hi*0x9e3779b97f4a7c15ULL;
   x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;x^=x>>31;
   size_t j=x&(slots.size()-1);
   while(slots[j]){
      auto &z=a[slots[j]-1];
      if(z.lo==lo && z.hi==hi){
         if(z.val+v<v)throw overflow_error("count");
         z.val+=v;return;
      }
      j=(j+1)&(slots.size()-1);
   }
   slots[j]=a.size()+1;
   a.push_back({lo,hi,v});
   if(a.size()+1>=slots.size())throw overflow_error("table");
 }
};
int main(int argc,char**argv){
 int n,e;cin>>n>>e;assert(n>0);
 vector<vector<U>> start(n);
 for(int i=0;i<e;i++){
   int a,b,c;cin>>a>>b>>c;
   assert(0<=a&&a<b&&b<c&&c<n&&c-a<128);
   start[a].push_back((U(1)<<(b-a))|(U(1)<<(c-a)));
 }
 constexpr int L=9;
 vector<array<vector<U>,L>> nexts(n+1);
 for(int i=0;i<n;i++)
    for(int j=i;j<min(i+L,n);j++)for(U e:start[j]){
       assert(((e<<(j-i))>>(j-i))==e);
       U t=(e|1)<<(j-i);
       for(int k=j-i;k<L;k++)if((t>>k)&1)nexts[i][k].push_back(t);
    }
 Table d,h;
 d.clear(1);d.add(0,1);
 long long work=0,peak=0;
 for(int i=0;i<n;i++){
    h.clear(d.a.size()*3/2+30);
    auto pass=[&](U m,V v){
       auto &g=nexts[i+1];
       for(int k=0;k<min(L,n-i-1);k++)if(!((m>>k)&1)){
         U t=0;
         for(auto e:g[k])if(!(m&e)){
            if(t){t=0;goto many;}
            t=e;
         }
         if(!t)return;
         m|=t;
         many:;
       }
       h.add(m,v);
    };
    for(auto it:d.a){
       U m=it.lo|(U(it.hi)<<64);
       if(m&1)pass(m>>1,it.val);
       else for(auto e:start[i])if(!(m&e))pass((m|e)>>1,it.val);
    }
    swap(d,h);
    work+=d.a.size();peak=max(peak,(long long)d.a.size());
    if(i%10==0)cerr<<i<<" "<<d.a.size()<<endl;
    if(d.a.size()>stoul(argv[1])) {cout<<"stop "<<i<<" peak "<<peak<<" work "<<work<<endl;return 2;}
 }
 assert(d.a.size()==1 && !d.a[0].lo && !d.a[0].hi);
 cout<<"done "<<d.a[0].val<<" peak "<<peak<<" work "<<work<<endl;
}
