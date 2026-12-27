#include <bits/stdc++.h>
using namespace std;
using u64=uint64_t;
using U=uint32_t;
using W=__uint128_t;
const int S=25000000;
const U PLIM=1000000000;
vector<int> sp;
vector<bool> table;
void setup(){
 sp.resize(S+1);
 for(int i=2;i<=S;i++)if(!sp[i]){
  sp[i]=i;
  if(i<=S/i)for(int j=i*i;j<=S;j+=i)if(!sp[j])sp[j]=i;
 }
 table.assign(PLIM/2,true);
 table[0]=false;
 for(U i=3;i<=PLIM/i;i+=2)if(table[i/2])
    for(U j=i*i;j<PLIM;j+=2*i)table[j/2]=false;
}
bool prime(u64 p){
 if(p%2==0)return false;
 if(p<PLIM)return table[p/2];
 for(u64 i=3;i*i<=p;i+=2)if(p%i==0)return false;
 return true;
}
struct Mod{
 u64 p,rec;
 Mod(u64 prime):p(prime),rec(UINT64_MAX/prime){}
 u64 mul(u64 a,u64 b)const{
   if(p>UINT32_MAX)return W(a)*b%p;
   u64 x=a*b;
   u64 y=x-uint64_t((W(x)*rec)>>64)*p;
   return y>=p?y-p:y;
 }
 u64 power(u64 a,u64 n)const{
   u64 b=1;
   for(;n;n/=2,a=mul(a,a))if(n&1)b=mul(a,b);
   return b;
 }
 int chi(u64 x)const{
   if(!x)return 0;
   return power(x,p/2)==1?1:-1;
 }
};
struct Test{
 int a,N,M,nf=0;
 int factors[16];
 vector<int> mlist;
 Test(int a_,int n):a(a_),N(n),M(a*n){
    for(int x:{a,N})while(x>1){
       int p=sp[x];
       if(find(factors,factors+nf,p)==factors+nf)factors[nf++]=p;
       while(x%p==0)x/=p;
    }
    // lcm(m,a)=M means m=N*g for g|a and gcd(N*g,a)=g
    for(int g=1;g<=a;g++)if(a%g==0&&gcd(N*g,a)==g&&N*g!=2)mlist.push_back(N*g);
 }
 u64 root(const Mod& f)const{
   for(u64 b=2;b<f.p;b++){
      u64 z=f.power(b,(f.p-1)/M);
      bool ok=true;
      for(int j=0;j<nf;j++)if(f.power(z,M/factors[j])==1){ok=false;break;}
      if(ok)return z;
   }
   abort();
 }
 bool blocked(const Mod& f,u64 z,int m)const{
   u64 u=f.power(z,M/m),v=f.power(u,m-1),A=f.power(u,a),B=f.power(v,a);
   int sign=0;
   for(int j=1,t=0;j<M&&t<60;j+=a){
     if(gcd(j,N)==1){
       u64 x=(2*f.p+5-u-v)%f.p;
       int c=f.chi((f.mul(x,x)+2*f.p-4)%f.p);
       if(c&&sign*c<0)return true;
       if(c)sign=c;
       t++;
     }
     u=f.mul(u,A);v=f.mul(v,B);
   }
   return false;
 }
 void check(){
   if(M<=200)return;
   int cnt=0;
   for(u64 p=M+1;cnt<6&&!mlist.empty();p+=M)if(prime(p)){
     Mod f(p);u64 z=root(f);
     int n=0;
     for(int m:mlist)if(!blocked(f,z,m))mlist[n++]=m;
     mlist.resize(n);cnt++;
   }
   for(int m:mlist)cout<<a<<" "<<N<<" "<<m<<'\n';
 }
};
int main(int argc,char**argv){
 assert(argc==3);setup();int a=atoi(argv[1]),limit=atoi(argv[2]);
 assert(a>0 && a<30 && limit>=1 && limit<=20000000);
 for(int n=1;n<=limit;n++){
    Test(a,n).check();
    if(n%1000000==0)cerr<<a<<" "<<n<<endl;
 }
 cerr<<"done "<<a<<" "<<limit<<" "<<1.*clock()/CLOCKS_PER_SEC<<endl;
}
