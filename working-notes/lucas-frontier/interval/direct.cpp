// Independent check by direct floor sums and all multipliers up to sign.
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int main(){
    int total=0, count=0;
    for(int m=5;m<=6001;m+=2) {
        vector<int> F(m), units;
        for(int j=1;j<m;j++) if(gcd(j,m)==1) {
            units.push_back(j);
            if(4*j>m && 2*j<m)
                for(int x=1;x<m;x++)
                    F[x]^=(((x%2?x:x+m)*j)/m)&1;
        }
        for(int t:units) if(t>1 && 2*t<m) {
            total++;
            bool ok=true;
            int b=F[t]^F[1];
            for(int x:units) if((F[x]^F[t*x%m])!=b){ok=false;break;}
            if(!ok)continue;
            for(int x=1;x<m;x++){
                int g=gcd(x,m);
                if((F[x]^F[t*x%m])!=(F[g]^F[t*g%m])){ok=false;break;}
            }
            if(ok){
                cout<<"m="<<m<<" t="<<t<<" unit bit="<<b<<endl;
                count++;
            }
        }
    }
    cout<<"total "<<total<<" periods "<<count<<endl;
}
