// g++ -O3 -std=c++17 -Wall -Wextra odd.cpp -o odd
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using word = uint64_t;

int mersenne(int a,int b){
    int parity=0;
    while (b>1){
        a%=b;
        assert(a);
        if(a==1)break;
        swap(a,b);
        parity^=1;
    }
    return parity;
}
int main(int argc,char**argv){
    int limit=argc>1?stoi(argv[1]):10000;
    assert(5<=limit && limit<=2000000);
    int survivors=0,levels=0,paired=0;
    int64_t total=0;
    vector<int> largest(limit+1,0);
    for(int i=2;i<=limit;++i)if(!largest[i])
        for(int j=i;j<=limit;j+=i)largest[j]=i;
    for(int m=5;m<=limit;m+=2){
        levels++;
        int q=largest[m],d=m;
        while(d%q==0)d/=q;
        bool pair=(d>1 && (q%d==1 || q%d==d-1));
        paired+=pair;
        vector<int> terms={m};
        for(int v=m;v>1;){
            int p=largest[v];
            while(v%p==0)v/=p;
            int n=terms.size();
            for(int i=0;i<n;i++)terms.push_back(terms[i]/p);
        }
        vector<word> flip(m/2+1);
        word target=0;
        auto add=[&](int r,word bit){
            assert(gcd(r,m)==1 && r%2==1);
            for(int t:terms)if(mersenne(r,t))target^=bit;
            for(int k=1;k<=r/2;k++){
                int j=int(int64_t(k)*m/r)+1;
                if(j<=m/2)flip[j]^=bit;
            }
        };
        for(int i=0,r=3;i<64;r+=2){
            if(gcd(r,m)!=1 || (pair && gcd(r+2*d,m)!=1))continue;
            word bit=word(1)<<i++;
            add(r,bit);
            if(pair)add(r+2*d,bit);
        }
        word row=0,prefix=0,full=0;
        vector<word> cuts={0};
        // An integer is a unit iff it is divisible by no prime factor.
        vector<char> skip(m/2+1);
        for(int v=m;v>1;){
            int p=largest[v];
            while(v%p==0)v/=p;
            for(int j=p;j<=m/2;j+=p)skip[j]=1;
        }
        for(int j=1;j<=m/2;j++){
            row^=flip[j];
            if(!skip[j])cuts.push_back(full^=row);
        }
        total+=cuts.size();
        bool alive=false;
        for(int k=0;k<int(cuts.size());k++){
            prefix=cuts[k];
            if(prefix==target || (prefix^full)==target){
                alive=true;
                cout<<m<<" "<<k<<"/"<<cuts.size()-1<<" "<<(prefix==target?"P":"S")<<(pair?" paired":"")<<"\n";
            }
        }
        survivors+=alive;
    }
    cout<<"limit "<<limit<<" odd levels "<<levels<<" paired "<<paired<<" cuts "<<total<<" surviving levels "<<survivors<<"\n";
}
