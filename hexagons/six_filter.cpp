// Exact box pruning for six equal faces. No lower bound on edge lengths.
// All coordinates stored in units of 1/N. A box contains continuous points.
#include <array>
#include <algorithm>
#include <vector>
#include <iostream>
#include <cassert>
#include <cstdint>
#include <sstream>
#include <string>
using namespace std;
using I=long long;
constexpr int N=1<<20;
constexpr I target=I(N)*N;
// s(i,d) = det(D_d,P_i). The domain stores upper bounds for all signed coordinates.
int opp(int x){return x/6*6+(x%6+3)%6;}
int rot(int x,int d){return x/6*6+(x%6+d+6)%6;}
struct Box{int h[36];};
struct Compare {int i,j,strict;}; // s_i <= s_j (strict if flagged)
struct Face {int line[6];};
struct Net {
 int n,b; vector<Compare> cmp; vector<Face> fs; vector<int> rays;
 long long calls=0,leaves=0; uint64_t mask=0; int cap;
 void init(istream &ss){
    ss>>n>>b;
    for(int i=0;i<6*n;++i){
        int w;ss>>w;
        if(w>=0){
            int j=6*w+i%6;
            cmp.push_back({i,j,0});
            cmp.push_back({opp(i),opp(j),0});
            cmp.push_back({rot(i,-1),rot(j,-1),1});
        }
    }
    for(int k=0;k<6;k++){
        int m;ss>>m;vector<int>p(m);
        for(auto &i:p)ss>>i;
        Face f;fill(f.line,f.line+6,-1);
        for(int i:p){
            f.line[i%6]=i;
        }
        fs.push_back(f);
        if(k<b){
            rays.push_back(p.back());
        }
    }
    assert(ss);
 }
 static I sq(int t){return t>0?I(t)*t:0;}
 // L[d] is lower bound on s_d = y,-x,-x-y,-y,x,x+y.
 static I area(const int *L){
    int w=-L[1]-L[4],h=-L[3]-L[0];
    if(w<=0||h<=0||-L[2]<=L[5])return 0;
    auto below=[&](int a){
        int z=a-L[4]-L[0];
        return sq(z)-sq(z-w)-sq(z-h)+sq(z-w-h);
    };
    return below(-L[2])-below(L[5]);
 }
 bool prune(Box &box){
   int *h=box.h;
   for(int pass=0;pass<12;pass++){
     bool changed=false;
     auto lower=[&](int i,int a){
        if(h[i]>a){h[i]=a;changed=true;}
     };
     for(auto [i,j,strict]:cmp){
        if(-h[opp(i)]+strict>h[j])return false;
        lower(i,h[j]);lower(opp(j),h[opp(i)]);
     }
     for(int i=0;i<6*n;i++){
        lower(i,h[rot(i,1)]+h[rot(i,-1)]);
        if(h[i]+h[opp(i)]<0||h[i]<=-N)return false;
     }
     for(auto &f:fs){
        int L[6],U[6];
        for(int d=0;d<6;d++){
           int i=f.line[d];
           L[d]=i<0?-N:-h[opp(i)];U[d]=i<0?-N:h[i];
        }
        if(area(L)<target||area(U)>target)return false;
        for(int d=0;d<6;d++){
           int i=f.line[d],l=L[d],u=U[d];
           if(i<0||u-l<2)continue;
           int m=l+(u-l)/2;
           L[d]=m;
           if(area(L)<target)lower(i,m);
           L[d]=l;U[d]=m;
           if(area(U)>target)lower(opp(i),-m);
           U[d]=u;
        }
     }
     if(!changed)break;
   }
   return true;
 }
 void search(Box box){
    if(mask==~uint64_t(0))return;
    if(++calls>500000){mask=~uint64_t(0);return;}
    if(!prune(box))return;
    int width=cap,j=-1;
    for(int i=0;i<n*6;i++){
        int w=box.h[i]+box.h[opp(i)];
        if(w>width){j=i;width=w;}
    }
    if(j<0){
        leaves++;
        for(int k=0;k<(1<<b);k++){
            bool good=true;
            for(int t=0;t<b;t++){
                int i=rays[t];
                if(box.h[(k>>t&1)?i:opp(i)]<0){good=false;break;}
            }
            if(good)mask|=uint64_t(1)<<k;
        }
        return;
    }
    int m=box.h[j]-width/2;
    Box sub=box;sub.h[j]=m;search(sub);
    box.h[opp(j)]=-m;search(box);
 }
};
int main(int argc,char **argv){
 string s;int id=0;
 while(getline(cin,s)){
    istringstream ss(s);
    Net a;a.init(ss);a.cap=argc>1?stoi(argv[1]):N/256;
    Box x;fill(x.h,x.h+36,N);a.search(x);
    cout<<id++<<" "<<a.b<<" "<<a.n<<" "<<a.calls<<" "<<a.leaves<<" "<<a.mask<<"\n";
 }
}
