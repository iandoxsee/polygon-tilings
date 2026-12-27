// Independent fixed-side exact cover. No network or polynomial elimination.
#include <array>
#include <set>
#include <numeric>
#include <vector>
#include <cmath>
#include <iostream>
#include <algorithm>
#include <cassert>
using namespace std;
struct Point {
    int x,y;
    Point operator+(Point p) const {return {x+p.x,y+p.y};}
    Point operator-(Point p) const {return {x-p.x,y-p.y};}
};
constexpr Point D[]={{1,0},{0,1},{-1,1},{-1,0},{0,-1},{1,-1}};
struct Tile {
    int xl,xh,yl,yh,sl,sh,shape;
    Point corner(int d) const {
        // vertex where the CCW side with direction d starts, with zero sides allowed
        switch(d){
          case 0:return {sl-yl,yl};case 1:return {xh,yl};case 2:return {xh,sh-xh};
          case 3:return {sh-yh,yh};case 4:return {xl,yh};default:return {xl,sl-xl};
        }
    }
    Tile translate(Point p) const {
        return {xl+p.x,xh+p.x,yl+p.y,yh+p.y,sl+p.x+p.y,sh+p.x+p.y,shape};
    }
    bool contains(Point p) const {
        return xl<=p.x&&p.x<=xh&&yl<=p.y&&p.y<=yh&&sl<=p.x+p.y&&p.x+p.y<=sh;
    }
    bool apart(Tile a) const {
        return a.xh<=xl||xh<=a.xl||a.yh<=yl||yh<=a.yl||a.sh<=sl||sh<=a.sl;
    }
    int mask(Point p) const {
        if(!contains(p))return 0;
        int bits=0;
        for(int i=0;i<6;i++)if(contains(p+D[i]))bits|=1<<i;
        return bits&((bits>>1)|(bits<<5));
    }
};
Tile chosen[201]; bool used[1000000];
vector<Tile> type[6][3];
long long nodes[201],sol;
int n,r; int val[1000000],hi; long long budget,calls;
void solve(int depth, int l, int h, int sum) {
    ++nodes[depth]; if(sol||++calls>budget)return;
    if(depth==r){
        sol++;cout<<n<<" "<<hi<<" ";
        for(int i=1;i<=r;i++){
            auto &t=chosen[i];
            cout<<t.xl<<" "<<t.xh<<" "<<t.yl<<" "<<t.yh<<" "<<t.sl<<" "<<t.sh<<" ";
        }
        cout<<"\n";
        return;
    }
    Point pick={0,0};int axis=-1,size=3;
    // Each uncovered component has a convex corner at a vertex of an existing tile
    // or the board. Use the first unit triangle of the narrowest such sector.
    for(int i=0;i<=depth&&size>1;i++)for(int d=0;d<6&&size>1;d++){
        Point p=chosen[i].corner(d);
        int bits=chosen[0].mask(p);
        for(int j=1;j<=depth;j++)bits&=~chosen[j].mask(p);
        for(int j=0;j<6;j++)if((bits>>j&1)&&!(bits>>((j+5)%6)&1)){
            int t=1;
            while(t<3&&(bits>>((j+t)%6)&1))++t;
            if(t<size){size=t;axis=j;pick=p;}
        }
    }
    assert(axis>=0);
    for(int k=1;k<=size;k++)for(auto &base:type[axis][k]){
        if(used[base.shape])continue;
        int v=val[base.shape],L=min(v,l),H=max(v,h),z=sum-v;
        if(H-L>hi||z<(3-depth)*(H-hi)||z>(3-depth)*(L+hi))continue;
        Tile t=base.translate(pick);
        if(t.xl< -n||t.yl< -n||t.sl< -n||t.xh>n||t.yh>n||t.sh>n)continue;
        int j=depth;
        while(j&&chosen[j].apart(t))j--;
        if(j)continue;
        chosen[depth+1]=t;
        used[t.shape]=true;solve(depth+1,L,H,z);used[t.shape]=false;
        if(sol||calls>budget)return;
    }
}
int main(int argc,char**argv){
    if(argc!=2){cerr<<"Expected a node budget as argument\n";return 2;}
    budget=stoll(argv[1]);
    int d; r=4; while(cin>>n>>d){
    if(n<2 || n>100 || d<0 || d>2)return 2;

    int area=6*n*n/r;
    hi=d;chosen[0]={-n,n,-n,n,-n,n,0};sol=calls=0;
    for(auto &dir:type)for(auto &v:dir)v.clear();
    set<array<int,6>> ids;
    vector<array<int,6>> labels;
    for(int area=6*n*n/4-1;area<=6*n*n/4+2;area++) for(int w=1;w<=2*n;w++)for(int h=1;h<=2*n;h++)
    for(int a=0;a<=min(w,h);a++){
        int d=2*w*h-a*a-area;
        if(d<0)continue;
        int b=int(sqrt(d));
        if(b*b!=d||b>min(w,h)||w+h-a-b>2*n)continue;
        array<int,6> key={w-a,h-b,b,w-b,h-a,a},tup=key;
        for(int t=0;t<2;t++){
            for(int j=0;j<6;j++){
                rotate(tup.begin(),tup.begin()+1,tup.end());key=min(key,tup);
            }
            reverse(tup.begin(),tup.end());
        }
        if(ids.insert(key).second)labels.push_back(key);
        int k=find(labels.begin(),labels.end(),key)-labels.begin();
        val[k]=area; Tile t={0,w,0,h,a,w+h-b,k};
        for(int d=0;d<6;d++){
            Point p=t.corner(d);
            int m=t.mask(p);
            if(!(m>>d&1))continue;
            int k=__builtin_popcount(m);
            assert(k==1||k==2);
            type[d][k].push_back(t.translate({-p.x,-p.y}));
        }
    }
    if((int)ids.size()>=r)solve(0,9999999,0,6*n*n);
    cerr<<n<<" "<<r<<" "<<area<<" "<<ids.size()<<" "<<calls<<" "<<(sol?"WIN":calls>budget?"open":"none")<<endl;

    }
}
