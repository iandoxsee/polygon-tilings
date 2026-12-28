// g++ -O3 -std=c++17 sign-blocks.cpp -lgmpxx -lgmp -o sign-blocks
// Emits m, outside kernel, kernel of Phi_m(alpha,beta)/Phi_m(-1).
// The last two columns are positive squarefree integers.
#include <gmpxx.h>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr U X=4294967295ULL;
constexpr int N=65536;
int main(){
    vector<mpz_class> L(N+1);
    // P_j is the product of all L_m over m|j, m>=2, with L_2=2.
    mpz_class a=0,b=1;
    for(int j=1;j<=N;j++){
        L[j]=b;
        mpz_class c=a+2*b;
        a=b;b=c;
    }
    for(int j=2;j<=N;j++)
        for(int i=2*j;i<=N;i+=j){
            if(!mpz_divisible_p(L[i].get_mpz_t(),L[j].get_mpz_t()))
                throw logic_error("division");
            mpz_divexact(L[i].get_mpz_t(),L[i].get_mpz_t(),L[j].get_mpz_t());
        }
    for(int m=3;m<=N;m++){
        if(m%7==0||m%30==0)continue;
        const U s=m%2?2*m:m, limit=X/s;
        if(s-1>limit)continue;
        mpz_class x=L[m];
        int rest=m;
        U inside=1,den=1;
        for(int p=2;p<=rest;p++)if(rest%p==0){
            do{rest/=p;}while(rest%p==0);
            while(mpz_divisible_ui_p(x.get_mpz_t(),p)){
                mpz_divexact_ui(x.get_mpz_t(),x.get_mpz_t(),p);
                if(inside%p==0)inside/=p;else inside*=p;
            }
            // Phi_m(-1)=p for m=2*p^a, otherwise one.
            if(m%2==0){
                int t=m/2;
                while(t%p==0)t/=p;
                if(t==1)den=p;
            }
        }
        if(mpz_perfect_square_p(x.get_mpz_t()))throw logic_error("missing witness");
        U local=inside%den==0?inside/den:inside*den;
        // The minimum u with x*u square is sf(x), necessarily +/-1 mod s
        // and equal to odd x mod 8. No integer factorization of x needed.
        U mod8=mpz_fdiv_ui(x.get_mpz_t(),8);
        bool found=false;
        for(U k=1;!found&&k*s<=limit+1;k++){
            for(U u:{k*s-1,k*s+1}){
                if(u>limit||u%8!=mod8)continue;
                mpz_class product=x*static_cast<unsigned long>(u);
                if(!mpz_perfect_square_p(product.get_mpz_t()))continue;
                cout<<m<<" "<<u<<" "<<local*u<<"\n";
                found=true;
                break;
            }
        }
    }
}
