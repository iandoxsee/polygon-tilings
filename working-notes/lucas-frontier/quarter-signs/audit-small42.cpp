// Independent local replay by doubling and direct divisor products.
// No period or rank prediction, no modular division. Test both signs
// separately and allow the largest prime twist even when unnecessary.
#include <iostream>
#include <fstream>
#include <numeric>
#include <vector>
#include <string>
using namespace std;

pair<int,int> lucas(int n, int P, int Q, int l) {
    if (!n) return {0,1};
    auto [a,b]=lucas(n/2,P,Q,l);
    int c=a*((2*b-P*a)%l)%l;
    int d=(b*b-Q*(a*a%l))%l;
    if(n%2) return {d,(P*d-Q*c)%l};
    return {c,d};
}
int main(){
    vector<vector<int>> chi(501);
    for(int l=3;l<=500;l+=2){
        bool prime=true;
        for(int d=3;d*d<=l;d+=2) if(l%d==0) prime=false;
        if(!prime) continue;
        chi[l].assign(l,-1);
        chi[l][0]=0;
        for(int a=1;a<l;a++) chi[l][a*a%l]=1;
    }
    ifstream f("small42.csv");
    string s;
    getline(f,s);
    int count=0,maxl=0,rows=0,n,A;
    char sep;
    while(f>>n>>sep>>A){
        rows++;
        vector<int> ds;
        int q=1,r=n;
        for(int d=1;d<=n;d++){
            if(n%d==0) ds.push_back(d);
            if(d>1 && r%d==0){
                q=d;
                r/=d;
                if(r%d==0) return 1;
            }
        }
        if(r!=1 || q==1 || sep!=',') return 2;
        for(int P=1;P<2*A;P++) for(int Q=A*(P-A)+1;Q<A*A;Q++){
            if(!Q || gcd(Q,P)>1 || P*P==4*Q || P*P==Q)continue;
            int mask=15;
            for(int l=3;l<=500 && mask;l+=2){
                if(chi[l].empty())continue;
                int v=1;
                for(int d:ds){
                    v=v*lucas(d,P,Q,l).first%l;
                    if(!v)break;
                }
                for(int i=0;i<4;i++){
                    int x=v*(i%2?-1:1)*(i>=2?q%l:1);
                    if(chi[l][(x%l+l)%l]==-1) mask&=~(1<<i);
                }
                if(!mask)maxl=max(maxl,l);
            }
            if(mask){cerr<<"failed "<<n<<" "<<P<<" "<<Q<<" "<<mask<<"\n";return 3;}
            count++;
        }
    }
    cout<<rows<<" indices, "<<count<<" doubling checks, maximum prime "<<maxl<<"\n";
    return rows==948 && count==1661300 ? 0 : 4;
}
