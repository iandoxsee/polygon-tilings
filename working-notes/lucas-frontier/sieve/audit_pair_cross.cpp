// Independent column-space test. Requires GNU libstdc++ bitset::_Find_first.
// A family passes iff its augmented target columns (T,1), together with
// the columns (B,0), span (0,1). No affine formulas or row masks.
#include <bitset>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Bits=bitset<1216>;
int inverse(int x,int d){
    for(int v=1;v<d;v++)if(v*x%d==1)return v;
    abort();
}
bool prime(int n){
    for(int i=2;i<n;i++)if(n%i==0)return false;
    return n>1;
}
int audit(int p,int s){
    int m=p*s;
    vector<int> units;
    for(int j=1;j<m;j++)if(gcd(m,j)==1)units.push_back(j);
    vector<Bits> mat(m),T(m+2);
    vector<vector<pair<int,int>>> switches(m);
    vector<vector<int>> family(s);
    for(int l:units){
        int k=inverse(l,s);
        if(2*k<s)family[k].push_back(l);
    }
    vector<vector<int>> reciprocals(m+1);
    for(int v:{p,s,m}){
        reciprocals[v].resize(v);
        for(int x=1;x<v;x++)if(gcd(x,v)==1)reciprocals[v][x]=inverse(x,v);
    }
    int n=0;
    for(int d:{m,s,p})for(int u=d-1;u>=2;u--)if(gcd(d,u)==1){
        for(int j:units){
            mat[j][n]=(((u-1)*j/d)+(u*j/d)+(j/d))%2;
            if((u-1)*j%d){
                for(int a=d-(u-1)*j%d;a<=m/2;a+=d)switches[a].push_back({j,n});
                for(int a=d;a<=m/2;a+=d)switches[a].push_back({j,n});
            }
        }
        for(int v:{p,s,m})if(d%v==0){
            int h=inverse(u,v);

            auto flag=[v](int t){return 2*((t%v+v)%v)>v;};
            for(int k=1;k<=s/2;k++)for(int l:family[k]){
                int b=reciprocals[v][l*(m/d)%v];
                if(flag(b*h)!=flag(b))T[l].flip(n);
            }
            for(int sign:{-1,1}){
                int b=inverse(m/d,v);
                if(d==m?flag(sign*(h-1)):(flag(b*h)!=flag(b)))T[sign<0?0:m].flip(n);
            }
        }
        n++;
    }
    assert(n<1216);
    vector<Bits> piv(n+1);
    auto reduce=[&](Bits w){
        auto i=w._Find_first();
        while(i<(size_t)n && piv[i].any()){
            w^=piv[i];
            i=w._Find_first();
        }
        return w;
    };
    auto odd=[&](const vector<int>& group){
        vector<int> added;
        bool live=false;
        for(int l:group){
            Bits z=T[l];z.set(n);
            z=reduce(z);
            if(z.none())continue;
            int i=z._Find_first();
            if(i==n){live=true;break;}
            piv[i]=z;added.push_back(i);
        }
        for(int i:added)piv[i].reset();
        return live;
    };
    int count=0;
    for(int a=0;a<=m/2;a++){
        for(auto [j,i]:switches[a])mat[j].flip(i);
        for(auto &v:piv)v.reset();
        for(int j:units){
            Bits z=reduce(mat[j]);
            if(z.any())piv[z._Find_first()]=z;
        }
        assert(reduce(T[0]).any() && reduce(T[m]).any());
        for(int k=1;k<=s/2;k++)if(odd(family[k])){
            count++;
            assert((m==15 && a==5 && k==2)||(m==77 && a==20 && k==5));
            for(int l:family[k])assert(reduce(T[l]).any()==(m!=15 || l!=8));
            if(m==77)for(int h=1;h<=p/2;h++){
                vector<int> group;
                for(int r=1;r<=s/2;r++)for(int l:family[r]){
                    int u=inverse(l,p);
                    if(u==h||u==p-h)group.push_back(l);
                }
                assert(!odd(group));
            }
        }
    }
    return count;
}
int main(){
    vector<pair<int,int>> pairs;
    for(int m=15;m<=1200;m+=2)for(int p=3;p*p<m;p+=2)
        if(!(m%p)&&prime(p)&&prime(m/p))pairs.push_back({p,m/p});
    int n=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:n)
    for(int i=0;i<(int)pairs.size();i++)n+=audit(pairs[i].first,pairs[i].second);
    assert(n==2);
    cout<<pairs.size()<<" pairs. Only two odd families at the larger prime. Only 15 survives both tests.\n";
}
