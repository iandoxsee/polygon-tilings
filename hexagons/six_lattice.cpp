// Independent fixed-side exact cover. No network or polynomial elimination.
#include <array>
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
    int xl,xh,yl,yh,sl,sh;
    Point corner(int d) const {
        // vertex where the CCW side with direction d starts, with zero sides allowed
        switch(d){
          case 0:return {sl-yl,yl};case 1:return {xh,yl};case 2:return {xh,sh-xh};
          case 3:return {sh-yh,yh};case 4:return {xl,yh};default:return {xl,sl-xl};
        }
    }
    Tile translate(Point p) const {
        return {xl+p.x,xh+p.x,yl+p.y,yh+p.y,sl+p.x+p.y,sh+p.x+p.y};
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
Tile chosen[7];
vector<Tile> type[6][3];
long long nodes[7],sol;
int n;
void solve(int depth) {
    ++nodes[depth];
    if(depth==6){
        sol++;
        for(int i=1;i<=6;i++){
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
        Tile t=base.translate(pick);
        if(t.xl< -n||t.yl< -n||t.sl< -n||t.xh>n||t.yh>n||t.sh>n)continue;
        int j=depth;
        while(j&&chosen[j].apart(t))j--;
        if(j)continue;
        chosen[depth+1]=t;
        solve(depth+1);
    }
}
int main(int argc,char**argv){
    n=stoi(argv[1]);chosen[0]={-n,n,-n,n,-n,n};
    int shapes=0;
    for(int w=1;w<=2*n;w++)for(int h=1;h<=2*n;h++)
    for(int a=0;a<=min(w,h);a++)for(int b=0;b<=min(w,h);b++){
        if(2*w*h-a*a-b*b!=n*n||w+h-a-b>2*n)continue;
        Tile t={0,w,0,h,a,w+h-b};
        shapes++;
        for(int d=0;d<6;d++){
            Point p=t.corner(d);
            int m=t.mask(p);
            if(!(m>>d&1))continue;
            int k=__builtin_popcount(m);
            assert(k==1||k==2);
            type[d][k].push_back(t.translate({-p.x,-p.y}));
        }
    }
    solve(0);
    cerr<<n<<" "<<shapes<<" types, "<<sol<<" covers. Nodes by depth:";
    for(auto c:nodes)cerr<<" "<<c;
    cerr<<"\n";
}
