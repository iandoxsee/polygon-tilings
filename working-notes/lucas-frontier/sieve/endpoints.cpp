// Check H by projecting onto a subset of the available coordinates.
// A printed survivor is inconclusive. No hash comparisons are used.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 int limit=argc>1?atoi(argv[1]):20000;
 if(limit<3 || limit>45000) return 1;
 long long levels=0, tested=0, left=0;
 for(int m=3;m<=limit;m++){
    int h=m,q=0,d=m;
    for(int p=2;d>1;p++) if(d%p==0){
        q=p; h=m;
        do {d/=p;h/=p;} while(d%p==0);
    }
    if(h==1)continue;
    ++levels;
    vector<int> base(2*h), units, tests;
    bool old=(q%h==1 || q%h==h-1);
    for(int j=1;j<m/2+(m%2);j++)if(gcd(m,j)==1)units.push_back(j);
    if(units.size()<=1)continue;
    units.pop_back(); // only proper, nonempty prefixes
    tested+=units.size();
    for(int r=1;r<2*m;r+=2)if(gcd(r,m)==1){
        int &b=base[old?r%(2*h):0];
        if(!b)b=r;
        else tests.push_back(r);
    }
    uint64_t state=m;
    for(int i=int(tests.size())-1;i>0;i--){
        state=state*6364136223846793005ULL+1;
        swap(tests[i],tests[(state>>32)%(i+1)]);
    }
    vector<unsigned char> alive(units.size(),1);
    size_t count=alive.size();
    for(int r:tests){
        int b=base[old?r%(2*h):0];
        unsigned x=0;
        for(size_t i=0;i<units.size();i++){
            unsigned j=units[i];
            x^=(r*j/m)^(b*j/m);
            if((x&1)&&alive[i]){alive[i]=0;--count;}
        }
        if(!count)break;
    }
    for(size_t i=0;i<units.size();i++)if(alive[i]){
        cout<<"unresolved "<<m<<" "<<units[i]<<'\n';++left;
    }
 }
 cout<<"through "<<limit<<", mixed levels "<<levels<<", interior prefixes "
     <<tested<<", unresolved "<<left<<'\n';
}
