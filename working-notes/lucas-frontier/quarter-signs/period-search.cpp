// Candidate generator only. All output is verified with integer arithmetic by period-proof.py.
#include <array>
#include <algorithm>
#include <cmath>
#include <iostream>
#include <random>
#include <vector>
#include <cassert>
using namespace std;
using ll=long long;
constexpr int N=7;
using V=array<ll,N>;
using R=array<long double,N>;
int p,d;
int mult[N][N][N];
R period;
mt19937 engine(3701);
int mod(ll a,int q){return (a%q+q)%q;}
V times(V a,V b,int q){
 V v{};
 for(int i=0;i<d;i++)for(int j=0;j<d;j++){
    ll z=a[i]*b[j];
    for(int l=0;l<d;l++)v[l]+=z*mult[i][j][l];
 }
 for(int i=0;i<d;i++)v[i]=mod(v[i],q);
 return v;
}
// Split the finite algebra until one coordinate remains.
V eval(int q){
 V w{},v{};
 for(int j=0;j<d;j++)w[j]=q-1;
 for(int trial=0;trial<200;trial++){
    V a{},z=w;
    for(int j=0;j<d;j++)a[j]=engine()%q;
    for(int k=(q-1)/2;k;k>>=1){
        if(k&1)z=times(z,a,q);
        a=times(a,a,q);
    }
    for(int i=0;i<d;i++)z[i]=(z[i]+w[i])%q;
    int b=0;
    while(b<d&&!z[b])b++;
    if(b==d)continue;
    w=z;
    ll inv=1;
    for(ll i=q-2,u=w[b];i;i>>=1,u=u*u%q)if(i&1)inv=inv*u%q;
    bool good=true;
    for(int i=0;i<d&&good;i++){
        a={};a[i]=1;
        V e=times(w,a,q);
        v[i]=e[b]*inv%q;
        for(int j=0;j<d;j++)if(e[j]!=w[j]*v[i]%q)good=false;
    }
    if(good)return v;
 }
 abort();
}
long double dot(R a,R b){
 long double s=0,t=0,u=0;
 for(int j=0;j<d;j++){s+=a[j];t+=b[j];u+=a[j]*b[j];}
 return p*u-((p-1)/d)*s*t;
}
void reduce(V *B){
 R bs[N],mu[N];
 long double n[N];
 auto row=[&](int i){
    R x{};
    for(int j=0;j<d;j++)x[j]=B[i][j];
    bs[i]=x;
    for(int j=0;j<i;j++){
        mu[i][j]=dot(x,bs[j])/n[j];
        for(int l=0;l<d;l++)bs[i][l]-=mu[i][j]*bs[j][l];
    }
    n[i]=dot(bs[i],bs[i]);
 };
 int i=1;row(0);
 while(i<d){
    row(i);
    for(int j=i-1;j>=0;j--){
        ll t=llround(mu[i][j]);if(!t)continue;
        for(int l=0;l<d;l++)B[i][l]-=t*B[j][l];
        for(int l=0;l<j;l++)mu[i][l]-=t*mu[j][l];
        mu[i][j]-=t;
    }
    if(n[i]>=(0.84L-mu[i][i-1]*mu[i][i-1])*n[i-1])i++;
    else {swap(B[i],B[i-1]);if(i==1)row(0);else i--;}
 }
}
ll norm(V x){
 long double n=1;
 for(int i=0;i<d;i++){
    long double z=0;
    for(int j=0;j<d;j++)z+=period[(i+j)%d]*x[j];
    n*=z;
 }
 return (abs(n)<4e18L)?llround(abs(n)):0;
}
vector<int> small;
bool smooth(ll n,int q){
 if(!n||n%q)return false;
 n/=q;
 for(ll l:small){
    if(l>=q||l*l>n)break;
    while(n%l==0)n/=l;
 }
 return n<q;
}
void solve(int q){
 V v=eval(q),B[N]{};
 for(int j=0;j<d;j++){
    B[0][j]=q;
    for(int i=1;i<d;i++)B[i][j]=v[i]+(j==i);
 }
 reduce(B);
 for(int trial=0;trial<30000;trial++){
    V x{};
    if(trial<d)x=B[trial];
    else for(int i=0;i<d;i++){
        int r=trial<700?1:trial<5000?2:4;
        int k=int(engine()%(2*r+1))-r;
        for(int j=0;j<d;j++)x[j]+=k*B[i][j];
    }
    if(!smooth(norm(x),q))continue;
    cout<<q;
    for(int j=0;j<d;j++)cout<<" "<<x[j];
    cout<<"\n";return;
 }
 cerr<<"miss "<<q<<"\n";
}
int main(){
 cin>>p>>d;
 for(int i=0;i<d;i++)for(int j=0;j<d;j++)for(int k=0;k<d;k++)cin>>mult[i][j][k];
 int x=1;
 for(int i=0;i<p-1;i++){
    period[i%d]+=cosl(2*acosl(-1.L)*x/p);
    x=x*2%p;
 }
 int bound=2000000;vector<bool> prime(bound,true);
 for(int i=2;i<bound;i++)if(prime[i]){
    small.push_back(i);
    for(int j=i+i;j<bound;j+=i)prime[j]=false;
 }
 int q;while(cin>>q)solve(q);
}
