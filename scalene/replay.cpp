// Replay local impossibility witnesses. No frontier data, heuristic, or search code imported.
// Orthogonal coordinates with physical position (x/2, y*sqrt(3)/2), scaled by S.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <vector>
#include <array>
#include <algorithm>
#include <set>
#include <iostream>
using namespace std;
using Z=__int128_t;
using L=long long;
struct V {
 L x,y;
 V operator+(V w)const{return {x+w.x,y+w.y};}
 V operator-(V w)const{return {x-w.x,y-w.y};}
 V operator*(L f)const{return {f*x,f*y};}
};
Z det(V u,V v){return Z(u.x)*v.y-Z(u.y)*v.x;}
Z dot(V u,V v){return Z(u.x)*v.x+3*Z(u.y)*v.y;}
using Poly=array<V,3>;
vector<Poly> placed;
Poly board;
Z square;
L S,X,a,b,c,states;
bool obtuse;
int countTiles;
set<Z> cosines;
FILE* input;
bool attainable[1024];
// In (cos, sin/sqrt(3)) coordinates. Use scale 4 S^2.
// Enumerate all angle sums strictly below pi in nondecreasing angle-index order.
void enumerate(Z x,Z y,int first){
 cosines.insert(x);
 for(int i=first;i<3;i++){
    L sign=obtuse?1:-1;
    L A[]={2*b+sign*a,2*a+sign*b,-sign*c}, B[]={a,b,c};
    Z u=x*A[i]-3*y*B[i],v=x*B[i]+y*A[i];
    if(v<=0)continue;
    assert(u%(2*c)==0 && v%(2*c)==0);
    enumerate(u/(2*c),v/(2*c),i);
 }
}
bool inside(V p){return p.y>=0 && p.x>=p.y && p.x+p.y<=2*X*S;}
bool between(V o,V p,V q){return det(p-o,q-o)==0&&dot(p-o,q-o)<=0;}
bool separate(const Poly& t,const Poly& r){
 for(int i=0;i<3;i++){
    V d=t[(i+1)%3]-t[i];
    Z level=det(d,t[i]);
    if(det(d,r[0])<=level&&det(d,r[1])<=level&&det(d,r[2])<=level)return true;
 }
 return false;
}
// The proposed angle must be empty and have supporting edges on both rays.
void corner(V p,V u,V v){
 assert(det(u,v)>0 && dot(u,u)==square && dot(v,v)==square && inside(p));
 bool back=false,front=false;
 for(int j=-1;j<(int)placed.size();j++){
    auto &t=j<0?board:placed[j];
    if(j>=0){
        bool touches=true,open=true;
        for(int i=0;i<3;i++){
            V d=t[(i+1)%3]-t[i];Z f=det(d,p-t[i]);
            if(f<0){touches=false;break;}
            if(f==0&&det(d,u+v)<0)open=false;
        }
        if(!touches)continue;
        assert(!open);
    }
    // board has clockwise order and its exterior is occupied
    for(int i=0;i<3;i++){
        V r=t[i],s=t[(i+1)%3],d=s-r;
        if(!between(p,r,s))continue;
        if(j<0)assert(det(d,u)<=0 && det(d,v)<=0);
        for(V z:{r-p,s-p})assert(!(det(u,z)>0&&det(z,v)>0));
        if(det(u,r-p)==0&&dot(u,r-p)>0)back=true;
        if(det(v,s-p)==0&&dot(v,s-p)>0)front=true;
    }
 }
 assert(back&&front);
}
// A licensed length requires full support on the back of the interval,
// plus a barrier to a tile extending past the far endpoint.
void verifyLength(V p,V d,int side,L length){
 if(!length)return;
 assert(length>0&&length<=X);
 V q=p+d*length;
 assert(inside(q));
 bool barrier=(q.y==0&&d.y<0)||(q.x==q.y&&d.x<d.y)||
              (q.x+q.y==2*S*X&&d.x+d.y>0);
 Z total=0,w=length*square;
 for(int j=-1;j<(int)placed.size();j++){
    auto &t=j<0?board:placed[j];
    for(int i=0;i<3;i++){
        V r=t[i],s=t[(i+1)%3];
        if(j>=0&&!barrier&&between(q,r,s)){
            for(V z:t)if(side*det(d,z-q)>0)barrier=true;
        }
        if(det(d,r-p)!=0||det(d,s-p)!=0)continue;
        Z l=dot(d,r-p),h=dot(d,s-p);
        if(side==1)swap(l,h);
        if(l<h)total+=max(Z(0),min(h,w)-max(l,Z(0)));
    }
 }
 // Collinear edges with the same orientation cannot overlap in positive length.
 assert(barrier&&total==w);
}
V axial(L x,L y){return {2*x+y,y};}
void visit(){
 L row[8];assert(fread(row,sizeof(L),8,input)==8);
 ++states;
 V p=axial(row[0],row[1]),u=axial(row[2],row[3]),v=axial(row[4],row[5]);
 L h=row[6],k=row[7];
 if(placed.empty())assert(p.x==0&&p.y==0&&u.x==2*S&&u.y==0&&v.x==S&&v.y==S);
 corner(p,u,v);
 verifyLength(p,u,1,h);
 verifyLength(p,v,-1,k);
 if(!attainable[h]||!attainable[k]||!cosines.count(dot(u,v)))return;
 array<L,3> lengths={a,b,c};
 sort(lengths.begin(),lengths.end());
 for(L d:lengths)for(L e:lengths)if(d!=e){
    if(placed.empty()&&!obtuse&&d!=b)continue; // reflection of the board exchanges the two options
    if(h&&(h<d||!attainable[h-d]))continue;
    L f=a+b+c-d-e;
    Z m=d*d+e*e-f*f,n=a*b,den=2*d*e;
    Z x=m*u.x-3*n*u.y,y=n*u.x+m*u.y;
    assert(x%den==0&&y%den==0);
    V r={L(x/den),L(y/den)};
    assert(dot(r,r)==square&&det(u,r)>0);
    if(det(r,v)<0||!cosines.count(dot(r,v)))continue;
    if(dot(r,v)==square&&k&&(k<e||!attainable[k-e]))continue;
    Poly t={p,p+u*d,p+r*e};
    if(!inside(t[1])||!inside(t[2]))continue;
    assert(dot(t[1]-t[2],t[1]-t[2])==f*f*square);
    bool ok=true;
    for(auto it=placed.rbegin();it!=placed.rend();++it)
        if(!separate(t,*it)&&!separate(*it,t)){ok=false;break;}
    if(!ok)continue;
    placed.push_back(t);
    assert((int)placed.size()<countTiles);
    visit();
    placed.pop_back();
 }
}
int main(int argc,char**argv){
 assert(argc==6);
 a=atoll(argv[1]);b=atoll(argv[2]);c=atoll(argv[3]);X=atoll(argv[4]);
 obtuse=c>b;
 assert(0<a&&a<b&&max(c,b)<=21&&X>0&&X<512&&a*a+b*b+(obtuse?1:-1)*a*b==c*c);
 S=1;for(int i=0;i<8;i++)S*=c;
 square=4*Z(S)*S;
 assert(X*X%(a*b)==0);
 countTiles=X*X/(a*b);
 board={V{0,0},V{X*S,X*S},V{2*X*S,0}};
 enumerate(square,0,0);
 for(int i=0;i*a<=X;i++)for(int j=0;i*a+j*b<=X;j++)
    for(int k=0;i*a+j*b+k*c<=X;k++)attainable[i*a+j*b+k*c]=true;
 input=fopen(argv[5],"rb");assert(input);
 visit();
 assert(fgetc(input)==EOF && !ferror(input));
 cout<<"Checked "<<states<<" nodes for "<<a<<","<<b<<","<<c<<" in side "<<X<<endl;
}
