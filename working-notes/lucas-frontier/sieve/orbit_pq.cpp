// Exhaust the three dyadic orbits of characters and all degree-one returns.
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cassert>
using namespace std;

int power(int a,int e,int q){
 long long b=1;
 while(e){if(e%2)b=b*a%q;e/=2;a=1LL*a*a%q;}
 return b;
}
bool prime(int n){for(int i=2;i*i<=n;i++)if(n%i==0)return false;return n>1;}
int main(){
#ifdef NDEBUG
#error Assertions are required
#endif
 int total=0,returns=0,rr=0,weak=0,strong=0,e0=0,e1=0,extended=0;
 for(int q=5;q<=2200;q+=2)if(prime(q))
 for(int p=3;p<q && p*q<=110000;p+=2)if(prime(p)){
    ++total;
    int n=p*q;
    vector<int> J;
    for(int i=1;i<=n/2;i++)if(i%p && i%q)J.push_back(i);
    vector<int> chars(p);
    vector<vector<int>> allowed={chars};
    // At a returning prime, x is the trace of a primitive p-th root.
    // V[p]=2 characterizes those traces once x=2 is excluded.
    if(q%p==1 || q%p==p-1){
      ++returns;
      for(int x=0;x<q;x++)if(x!=2){
        vector<int> V={2,x};
        for(int i=2;i<=p;i++)V.push_back((x*V[i-1]-V[i-2]+q)%q);
        if(V[p]!=2)continue;
        ++rr;
        for(int i=0;i<p;i++){
          int h=V[i*((p+1)/2)%p];
          assert(h!=0);
          chars[i]=power(h,(q-1)/2,q)==q-1;
        }
        allowed.push_back(chars);
      }
      assert(int(allowed.size())==(p+1)/2);
    }
    int h=J.size();
    vector<int> classes(h+1);
    vector<int> wanted(allowed.size());
    // classes[k] is the identifier of the vector of parities for the
    // first k unit representatives. Keep a vector exactly when it agrees
    // with at least one target. The two children of class b have codes
    // 2b and 2b+1 before compaction. No hashing or collision assumption.
    auto test=[&](int m){
      long long a=m%n;
      vector<int> rows(2*allowed.size(),-1);
      int k=0;
      for(unsigned r=0;r<wanted.size();r++) {
        int x=2*wanted[r]+allowed[r][a%p];
        if(rows[x]<0)rows[x]=k++;
        wanted[r]=rows[x];
      }
      int parity=0,alive=0;
      for(int i=1;i<h;i++){
        int x=J[i-1]*a%n;
        parity^=min(x,n-x)&1;
        if(classes[i]<0)continue;
        classes[i]=rows[2*classes[i]+parity];
        alive+=classes[i]>=0;
      }
      return alive;
    };
    int alive=test(q);
    int m=1;
    do{
      if(!alive)break;
      alive=test(m);
      if(!alive)break;
      alive=test(p*m);
      m=2*m%n;
    }while(m!=1 && m!=n-1);
    if(alive){
      weak++;
      m=1;
      do{
        if(!alive)break;
        alive=test(q*m);
        m=2*m%p;
      }while(m!=1 && m!=p-1);
      if(alive){
        strong++;
        int s0=0,s1=0,ext=0;
        for(int j=1;j<h;j++)if(classes[j]>=0){
           s0+=classes[j]==wanted[0];
           if(find(wanted.begin()+1,wanted.end(),classes[j])!=wanted.end())++s1;
        }
        // Final test: add the three orbits of triple multipliers.
        for(int a:{1,p,q}){
          int x=(3*a)%n;
          if(!x)continue;
          int u=x;
          do {
            if(!alive)break;
            alive=test(u);u=2*u%n;
          }while(u!=x && u!=n-x);
        }
        ext=alive; e0+=s0; e1+=s1; extended+=ext;
        printf("p %d q %d E0 %d E1 %d extended %d\n",p,q,s0,s1,ext);
      }
    }
 }
 printf("tests %d, returns %d places %d, weak %d, strong %d\n",total,returns,rr,weak,strong);
 printf("residual cuts E0 %d E1 %d extended %d\n",e0,e1,extended);
}
