// Direct, unsigned product check on all support-cost.py regions.
// No congruence filters. Compile with -O3 -std=c++17 -lgmpxx -lgmp.
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <numeric>
#include <utility>
using namespace std;
pair<mpz_class,mpz_class> pair_at(int i,int p,int q){
    if(i==1) return {1,p};
    auto [x,y]=pair_at(i/2,p,q);
    mpz_class w=y*y-q*(x*x);
    if (i%2) return {w,y*(p*y-2*q*x)};
    return {x*(2*y-p*x),w};
}
int main(){
    int n,pm,qm,u,rows=0,total=0;
    while(cin>>n>>pm>>qm>>u){
        ++rows;
        vector<int> cuts;
        int r=n;
        for(int i=2;i<=r;++i) if(r%i==0){
            cuts.push_back(n/i);
            while(r%i==0) r/=i;
        }
        for(int p=1;p<=pm && 512*p<=u;p++)
          for(int q=-qm;q<=qm;q++){
            if(q==0 || gcd(p,q)!=1 || (p<=2 && q==1)) continue;
            if(1LL*p*1024*u>1LL*u*u+1048576LL*q) continue;
            mpz_class a=pair_at(n,p,q).first;
            a=abs(a);
            mpz_class old=1;
            for (int j:cuts){
                mpz_class b=pair_at(j,p,q).first;
                mpz_lcm(old.get_mpz_t(),old.get_mpz_t(),b.get_mpz_t());
            }
            if(!a || !old || !mpz_divisible_p(a.get_mpz_t(),old.get_mpz_t()))return 1;
            mpz_divexact(a.get_mpz_t(),a.get_mpz_t(),old.get_mpz_t());
            for(;;){
                unsigned long d=mpz_gcd_ui(nullptr,a.get_mpz_t(),n);
                if(d==1)break;
                mpz_divexact_ui(a.get_mpz_t(),a.get_mpz_t(),d);
            }
            if(mpz_perfect_square_p(a.get_mpz_t())){
                cerr<<"Failure "<<p<<" "<<q<<" "<<n<<endl;
                return 2;
            }
            total++;
          }
        if(n==651 || n==1302)cout<<"Through "<<n<<" checked "<<total<<endl;
    }
    cout<<"Indices "<<rows<<"  exact LCM tests "<<total<<endl;
    if(rows!=3463 || total!=2268810)return 3;
    cout<<"No odd-multiplicity failures."<<endl;
}
