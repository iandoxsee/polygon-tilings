// Two different affine relaxations, evaluated by a single elimination.
// The exceptional labels are tested individually. C++17, optional OpenMP.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <vector>
using namespace std;
using W=uint64_t;
constexpr int bound=1200;
using Row=array<W,32>; // 1200 unknowns and at most 602 target bits
W bit(int i){return W(1)<<(i%64);}
bool prime(int p){
    for(int i=2;i*i<=p;++i)if(p%i==0)return false;
    return p>=2;
}
int inv(int d,int x){
    for(int y=1;y<d;++y)if(x*y%d==1)return y;
    abort();
}
struct Test {int d,u;};
string run(int p,int s){
    int m=p*s;
    vector<int> U;
    vector<Test> tests;
    for(int d:{p,s,m})for(int u=1;u<d;u++)if(gcd(u,d)==1){
        if(d==m)U.push_back(u);
        if(u!=1)tests.push_back({d,u});
    }
    int n=U.size(), r=tests.size();
    int left=(n+63)/64, width=left+(n/2+2+63)/64;
    assert(width<=32 && p<64);
    vector<Row> M(r), A(r);
    vector<vector<pair<int,int>>> changes(m/2+1);
    // Order ordinary targets by c mod s, then by c mod p. Choose the
    // sign of c with 1 <= c mod s <= (s-1)/2.
    auto index=[&](int h,int k){return (k-1)*(p-1)+h-1;};
    for(int i=0;i<r;i++){
        auto [d,u]=tests[i];
        for(int j=0;j<n;j++){
            int x=U[j], z=(u-1)*x;
            if(((z/d)^(u*x/d)^(x/d))&1)M[i][j/64]^=bit(j);
            if(z%d){
                for(int a=d-z%d;a<=m/2;a+=d)changes[a].push_back({i,j});
                for(int a=d;a<=m/2;a+=d)changes[a].push_back({i,j});
            }
        }
        int w=inv(d,u), f=inv(d,m/d);
        auto H=[](int z,int v){return 2*((z%v+v)%v)>v;};
        auto goal=[&](int c,int sign){
            if(d!=m)return H(c*f%d*w,d)^H(c*f,d);
            int t=0;
            for(int v:{p,s,m})
                t^=sign?H(sign*(w-1),v):H(c*w,v)^H(c,v);
            return t;
        };
        for(int c:U)if(c%s<=s/2){
            int k=index(c%p,c%s);
            if(goal(c,0))M[i][left+k/64]|=bit(k);
        }
        for(int t=0;t<2;t++){
            int k=n/2+t;
            if(goal(1,2*t-1))M[i][left+k/64]|=bit(k);
        }
    }
    int crossed=0,first=0,exceptions=0,individual=0;
    ostringstream details;
    vector<int> piv(n),checks;
    for(int a=0;a<=m/2;a++){
        for(auto [i,j]:changes[a])M[i][j/64]^=bit(j);
        A=M;
        fill(piv.begin(),piv.end(),-1);
        checks.clear();
        Row bad{};
        for(int i=0;i<r;i++){
            int b=0;
            while(true){
                while(b<left && !A[i][b])++b;
                if(b==left){
                    checks.push_back(i);
                    for(int k=left;k<width;++k)bad[k]|=A[i][k];
                    break;
                }
                int j=64*b+__builtin_ctzll(A[i][b]);
                int &v=piv[j];
                if(v<0){v=i;break;}
                for(int k=b;k<width;k++)A[i][k]^=A[v][k];
            }
        }
        for(int k=0;k<n/2+2;k++)if(!(bad[left+k/64]&bit(k))){
            if(k<n/2)++individual;
            else ++exceptions;
        }
        bool live=false;
        for(int k=1;k<=s/2;k++){
            int start=index(1,k), pos=left+start/64, shift=start%64;
            W mask=bit(p-1)-1, want=mask, basis[64]={};
            for(int i:checks){
                W t=A[i][pos]>>shift;
                if(shift+p-1>64)t|=A[i][pos+1]<<(64-shift);
                t&=mask;
                while(t){
                    W &z=basis[__builtin_ctzll(t)];
                    if(!z){z=t;break;}
                    t^=z;
                }
                while(want && basis[__builtin_ctzll(want)])want^=basis[__builtin_ctzll(want)];
                if(!want)break;
            }
            if(want){
                live=true; first++;
                details<<" a="<<a<<" k="<<k;
            }
        }
        if(!live)continue;
        // To block this cutoff the other way, hold c mod p fixed up to
        // simultaneous sign. Include BOTH signs in the stored ordering.
        for(int h=1;h<=p/2;h++){
            Row mask{};
            for(int k=1;k<=s/2;k++)for(int i:{h,p-h}){
                int j=index(i,k);mask[left+j/64]|=bit(j);
            }
            vector<Row> basis(64*width);
            auto reduce=[&](Row t,bool save){
                for(int j=left;j<width;j++)while(t[j]){
                    Row &z=basis[j*64+__builtin_ctzll(t[j])];
                    if(!z[j]){
                        if(save)z=t;
                        return false;
                    }
                    for(int b=j;b<width;b++)t[b]^=z[b];
                }
                return true;
            };
            for(int i:checks){
                Row t{};
                for(int j=left;j<width;j++)t[j]=A[i][j]&mask[j];
                reduce(t,true);
            }
            if(!reduce(mask,false)){
                ++crossed;
                details<<" h="<<h;
            }
        }
    }
    ostringstream out;
    out<<p<<" "<<s<<" "<<first<<" "<<crossed<<" "<<individual<<" "<<exceptions<<details.str();
    return out.str();
}
int main(){
    vector<pair<int,int>> P;
    for(int p=3;p*p<bound;p+=2)if(prime(p))
        for(int s=p+2;s*p<=bound;s+=2)if(prime(s))P.push_back({p,s});
    cout<<"p s first crossed individual signs"<<endl;
    #pragma omp parallel for schedule(dynamic) ordered
    for(int i=0;i<(int)P.size();i++){
        string out=run(P[i].first,P[i].second);
        #pragma omp ordered
        cout<<out<<endl;
    }
}
