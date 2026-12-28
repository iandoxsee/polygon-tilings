// Independent exclusion of m>=67. No large integers.
// g++ -O3 -std=c++17 sign-audit.cpp -o sign-audit && ./sign-audit
#include <cstdint>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace std;
using U=uint64_t;
constexpr U X=4294967295ULL;
struct Field {
    unsigned l;
    vector<int> chi, pell;
    Field(unsigned p):l(p),chi(l,-1){
        chi[0]=0;
        for(unsigned i=1;i<l;i++)chi[i*i%l]=1;
        unsigned a=0,b=1;
        do{
            pell.push_back(chi[a]);
            unsigned c=(2*b+a)%l;a=b;b=c;
        }while(a||b!=1);
    }
};
int main(){
    vector<Field> fields;
    for(unsigned l=3;l<=3000;l+=2){
        bool prime=true;
        for(unsigned i=3;i*i<=l;i+=2)if(l%i==0)prime=false;
        if(prime)fields.emplace_back(l);
    }
    U trials=0,peak=0;
    for(unsigned m=67;m<=65536;m++){
        if(!(m%7)||!(m%30))continue;
        const U s=m%2?2*m:m;
        if(s*(s-1)>X)continue;
        vector<unsigned> idx{m};
        unsigned rest=m,q=0;
        for(unsigned p=2;p<=rest;p++)if(rest%p==0){
            q=p;
            while(rest%p==0)rest/=p;
            int size=idx.size();
            for(int i=0;i<size;i++)idx.push_back(idx[i]/p);
        }
        vector<pair<const Field*,int>> tests;
        for(const auto& f:fields){
            int v=1;
            for(auto j:idx)v*=f.pell[j%f.pell.size()];
            if(v)tests.emplace_back(&f,v);
            if(tests.size()==100)break;
        }
        // Only the largest index prime could contribute to the inside
        // kernel. Try both possibilities, including redundant ones.
        for(U k=1;k*s<=X/s+1;k++)for(U u:{k*s-1,k*s+1}){
            if(u*s>X)continue;
            ++trials;
            bool plain=true,scaled=true;
            for(const auto& test:tests){
                const Field& f=*test.first;
                int v=test.second*f.chi[u%f.l];
                if(v<0)plain=false;
                if(v*f.chi[q%f.l]<0)scaled=false;
                if(!plain&&!scaled){if(peak<f.l)peak=f.l;break;}
            }
            if(plain||scaled){
                cerr<<"unresolved "<<m<<" "<<u<<" "<<q<<"\n";
                throw logic_error("increase test budget");
            }
        }
    }
    cout<<trials<<" pairs, largest final witness "<<peak<<"\n";
}
