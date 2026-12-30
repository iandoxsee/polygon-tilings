// Independent finite check of the divisor-level signature diagnostic.
// Use even multipliers and parity of the nearest integer, not folded minima.
// Read a list of odd conductors from stdin. For each reference we allow
// the equality between the empty and full prefixes.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#include <numeric>
using namespace std;

void check(int n) {
    assert(n>=17 && n%2);
    vector<int> ds,ids;
    for(int d=3;d<=n;d+=2) if(n%d==0)ds.push_back(d);
    for(int i=1;i<=n/2;i++) if(gcd(i,n)==1)ids.push_back(i);
    const int h=ids.size();
    int a=upper_bound(ids.begin(),ids.end(),n/3)-ids.begin(),b=upper_bound(ids.begin(),ids.end(),n/6)-ids.begin();
    // flags for references 0,1/3,1/6. Indices here are prefix lengths.
    vector<unsigned char> live(h,7),par(h+1);
    live[0]^=1;live[a]^=2;live[b]^=4;
    int leftmask=7;
    long long tests=0;
    for(int f:{3,5,7}) {
        if(!leftmask) break;
        for(auto it=ds.rbegin();it!=ds.rend() && leftmask;++it){
            long long d=*it;
            if(d%f==0)continue;
            long long m=2;
            do {
                // m is always even, reduce modulo 2d after doubling.
                long long z=m*f%(2*d);
                for(int j=1;j<=h;j++) {
                    long long x=ids[j-1];
                    par[j]=par[j-1]^(((m*x+d/2)/d+(z*x+d/2)/d)&1);
                }
                assert(par[h]==0);
                int target=2*par[a]+4*par[b];
                leftmask=0;
                for(int j=0;j<h;j++){
                    live[j]&=par[j]?target:(7-target);
                    leftmask|=live[j];
                }
                ++tests;
                m=2*m%(2*d);
            }while(m!=2 && m!=2*d-2 && leftmask);
        }
    }
    cout<<n<<" reps "<<h<<" tests "<<tests<<" survivors "<<leftmask;
    for(int j=0;j<h;j++)if(live[j])cout<<" "<<j<<":"<<int(live[j]);
    cout<<endl;
}
int main(){int n;while(cin>>n)check(n);}
