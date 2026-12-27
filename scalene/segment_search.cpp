#ifdef NDEBUG
#error Assertions are required for exact arithmetic.
#endif
// Triangular coordinates (basis at 60 degrees). All geometric decisions are exact.
#include <algorithm>
#include <iostream>
#include <cstdio>
#include <vector>
#include <cassert>
#include <set>
#include <array>
#include <cstdint>
using namespace std;
using I=long long;
using W=__int128_t;
I a,b,c,X,M,H;
bool obtuse;
int N;
struct P{
 I x,y;
 P operator+(P q)const{return{x+q.x,y+q.y};}
 P operator-(P q)const{return{x-q.x,y-q.y};}
 P operator-()const{return{-x,-y};}
 P operator*(I d)const{return{x*d,y*d};}
 P operator/(I d)const{assert(x%d==0&&y%d==0);return{x/d,y/d};}
 bool operator==(P q)const{return x==q.x&&y==q.y;}
 bool operator!=(P q)const{return !(*this==q);}
};
ostream& operator<<(ostream&o,P p){return o<<p.x<<","<<p.y;}
W cross(P p,P q){return W(p.x)*q.y-W(p.y)*q.x;}
W dot(P p,P q){return W(p.x)*(2*q.x+q.y)+W(p.y)*(2*q.y+q.x);}
bool left(P p,P q){return cross(p,q)>0;}
bool in(P p){return p.x>=0&&p.y>=0&&p.x+p.y<=H;}

bool on(P p,P q,P r){
 return min(p.x,q.x)<=r.x&&r.x<=max(p.x,q.x)&&min(p.y,q.y)<=r.y&&r.y<=max(p.y,q.y)&&cross(p-q,p-r)==0;
}
bool between(P u,P v,P d){
 if(d==u||d==v)return false;
 if(left(u,v))return left(u,d)&&left(d,v);
 return !(left(v,d)&&left(d,u));
}
struct Sector{P p,u,v;};
struct Tri{
 P t[3],d[3];
 I box[6];
 void init(){
    I x=t[0].x,y=t[0].y,s=x+y;
    I mn[]={x,y,s,-x,-y,-s};
    for(int j=1;j<3;j++){
        x=t[j].x;y=t[j].y;s=x+y;
        I vals[]={x,y,s,-x,-y,-s};
        for(int k=0;k<6;k++)mn[k]=min(mn[k],vals[k]);
    }
    for(int k=0;k<6;k++)box[k]=mn[k];
 }
 bool sep(const Tri& q)const{
    for(int i=0;i<3;i++){
        P u=t[i],e=d[i];
        if(!left(e,q.t[0]-u)&&!left(e,q.t[1]-u)&&!left(e,q.t[2]-u))return true;
    }
    return false;
 }
 bool apart(const Tri&q)const{
    for(int i=0;i<3;i++)if(box[i]+q.box[i+3]>0||q.box[i]+box[i+3]>0)return true;
    return sep(q)||q.sep(*this);
 }
};
struct Rule{int d,e,f;};
vector<Rule> rules;
bool sumOK[4096];
Tri ts[512];I nodes=0,cut[10]={},counts[512]={};
int maxn=0;
I limit;
bool stopped=false;
FILE* proof=nullptr;
void record(const Sector&g,int B,int E){
 if(!proof)return;
 I row[]={g.p.x,g.p.y,g.u.x,g.u.y,g.v.x,g.v.y,B,E};
 assert(fwrite(row,sizeof row,1,proof)==1);
}

P rotate(P u,Rule r){
 // unit vector turned through the angle at adjacent sides d,e
 I l=r.d*r.d+r.e*r.e-r.f*r.f-a*b, h=2*a*b;
 P v={u.x*l-u.y*h,u.y*l+(u.x+u.y)*h};
 return v/(2*r.d*r.e);
}
// Return the length of a segment blocked at both ends, or zero if open.
// No integrality assumption on an open segment.
int stop(const vector<Sector>&fs,P o,P u,bool back){
 W best=0;bool blocked=false;
 for(auto &s:fs){
    if((back?s.u:s.v)!=-u)continue;
    P delta=s.p-o;
    if(cross(u,delta)!=0)continue;
    W h=dot(u,delta);
    if(h<=0 || (best&&h>=best))continue;
    best=h;blocked=left(s.u,s.v);
 }
 assert(best);
 if(!blocked)return 0;
 W unit=2*W(M)*M;
 if(best%unit)return 0;
 assert(best/unit<=X);
 return best/unit;
}
bool subtract(vector<Sector>&fs,P p,P l,P r){
 for(int i=0;i<(int)fs.size();i++){
    auto g=fs[i];
    if(g.p!=p)continue;
    if((l==g.u||between(g.u,g.v,l))&&(r==g.v||between(g.u,g.v,r))){
        fs[i]=fs.back();fs.pop_back();
        if(g.u!=l)fs.push_back({p,g.u,l});
        if(g.v!=r)fs.push_back({p,r,g.v});
        return true;
    }
 }
 return false;
}
bool update(const vector<Sector>&fs,vector<Sector>&ns,int depth){
 auto &T=ts[depth];ns=fs;
 for(int j=0;j<3;j++){
    P p=T.t[j],l=T.d[j],r=-T.d[(j+2)%3];
    if(!subtract(ns,p,l,r)){
        // Newly introduced point. Start with the full plane, or the half-plane along an old edge.
        P u={0,0};
        if(p.y==0)u={M,0};
        else if(p.x+p.y==H)u={-M,M};
        else if(p.x==0)u={0,-M};
        else for(int i=depth-1;i>=0&&u==P{0,0};i--)for(int k=0;k<3;k++)
           if(on(ts[i].t[k],ts[i].t[(k+1)%3],p)){u=-ts[i].d[k];break;}
        if(u==P{0,0})ns.push_back({p,r,l});
        else{
            ns.push_back({p,u,-u});
            bool ok=subtract(ns,p,l,r);assert(ok);
        }
    }
 }
 for(int j=0;j<3;j++){
    P p=T.t[j],q=T.t[(j+1)%3],u=T.d[j];
    for(auto &s:fs)if(s.p!=p&&s.p!=q&&on(p,q,s.p)){
        if((u==s.u||between(s.u,s.v,u))&&(-u==s.v||between(s.u,s.v,-u))){
            bool ok=subtract(ns,s.p,u,-u);assert(ok);
        }
    }
 }
 return true;
}
bool complete(int depth){
 cout<<"Solution "<<depth<<" scale "<<M<<endl;
 for(int j=0;j<depth;j++)cout<<ts[j].t[0]<<" "<<ts[j].t[1]<<" "<<ts[j].t[2]<<endl;
 return true;
}
// Full angle decomposition test in the open half-plane.
set<pair<W,W>> angles;
void prepare(W x,W y){
    if(y<0 || (y==0&&x<0))return;
    if(!angles.insert({y,2*x+y}).second)return;
    if(y>0 && y*c<W(a)*M*M && 2*x+y<0)return;
    // Add gamma, alpha and beta in triangular coordinates. Unit scale M^2.
    if(obtuse){
        prepare(-x-y,x);
        W p=b*x-a*y, q=a*x+(a+b)*y;
        assert(p%c==0&&q%c==0);
        prepare(p/c,q/c);
        p=a*x-b*y;q=b*x+(a+b)*y;
        assert(p%c==0&&q%c==0);
        prepare(p/c,q/c);
        return;
    }
    prepare(-y,x+y);
    W p=(b-a)*x-a*y, q=a*x+b*y;
    assert(p%c==0&&q%c==0);
    prepare(p/c,q/c);
    p=(a-b)*x-b*y;q=b*x+a*y;
    assert(p%c==0&&q%c==0);
    prepare(p/c,q/c);
}
bool allowed(P u,P v){
    return angles.count({cross(u,v),dot(u,v)});
}

bool search(const vector<Sector>&fs,int depth){

 if(++nodes>limit){stopped=true;return false;}
 ++counts[depth];maxn=max(depth,maxn);
 if(fs.empty()){assert(depth==N);return complete(depth);}
 if(depth==N){assert(false);}
 vector<Tri> best;Sector query;int b0=0,e0=0;
 I score=10000*H;
 for(auto &g:fs){
    P p=g.p,u=g.u,v=g.v;
    if(!left(u,v))continue;
    if(!allowed(u,v)){cut[2]++;record(g,0,0);return false;}
#ifdef NO_SEGMENTS
    int B=0,E=0;
#else
    int B=stop(fs,p,u,false),E=stop(fs,p,v,true);
#endif
    if(!sumOK[B]||!sumOK[E]){cut[0]++;record(g,B,E);return false;}
    vector<Tri> good;
    for(auto r:rules){
#ifdef NO_SEGMENTS
        if(depth==0&&!obtuse&&r.d!=(X==48?b:a))continue;
#else
        if(depth==0&&!obtuse&&r.d!=b)continue; // symmetry at the origin
#endif
        if(B&&(B<r.d||!sumOK[B-r.d]))continue;
        P w=rotate(u,r);
        if(w==v){
           if(E&&(E<r.e||!sumOK[E-r.e]))continue;
        }else{
           if(!left(w,v))continue;
           // Any positive residual gap must itself be a sum of tile angles.
           if(!allowed(w,v))continue;
        }
        P q=p+u*r.d,s=p+w*r.e;
        if(!in(q)||!in(s))continue;
        Tri t={{p,q,s},{u,(s-q)/r.f,-w},{}};
        t.init();
        bool ok=true;
        for(int j=depth-1;j>=0;j--)if(!t.apart(ts[j])){ok=false;break;}
        if(ok)good.push_back(t);
    }
    if(good.empty()){cut[1]++;record(g,B,E);return false;}
    I priority=20;
#ifdef NO_SEGMENTS
    if(X==48)priority=10;
#endif
    I val=good.size()==1?0:((p.x+p.y)*priority+H*good.size());
    if(val<score){best=move(good);score=val;query=g;b0=B;e0=E;}
    if(!score)break;
 }
 assert(!best.empty());record(query,b0,e0);
 vector<Sector> ns;
 for(auto &t:best){
    ts[depth]=t;
    if(update(fs,ns,depth)&&search(ns,depth+1))return true;
    if(stopped)return false;
 }
 return false;
}
int main(int argc,char**argv){
 assert(argc>=5);
 a=stoll(argv[1]);b=stoll(argv[2]);c=stoll(argv[3]);X=stoll(argv[4]);N=X*X/(a*b);limit=argc>5?stoll(argv[5]):100000000;
 obtuse=c>b;
 assert(0<a&&a<b&&max(c,b)<=21&&X>0&&X<512);
 M=1;for(int i=0;i<8;i++)M*=c;
 H=X*M;
 assert(a*a+b*b+(obtuse?1:-1)*a*b==c*c&&N<510&&X<4096&&X*X==N*a*b);
 array<int,3> w={(int)a,(int)c,(int)b};
 sort(w.begin(),w.end());
 do{rules.push_back({w[0],w[1],w[2]});}while(next_permutation(w.begin(),w.end()));
 prepare(W(M)*M,0);cerr<<"directions "<<angles.size()<<endl;
 sumOK[0]=true;
 for(int i=1;i<=X;i++)for(int d:w)if(i>=d&&sumOK[i-d])sumOK[i]=true;
 vector<Sector> start={{{0,0},{M,0},{0,M}},{{H,0},{-M,M},{-M,0}},{{0,H},{0,-M},{M,-M}}};
#ifdef NO_SEGMENTS
 if(argc>6){cerr<<"No transcript in NO_SEGMENTS mode"<<endl;return 2;}
#endif
 if(argc>6){proof=fopen(argv[6],"wb");assert(proof);}
 bool y=search(start,0);
 if(proof)assert(fclose(proof)==0);
 cout<<a<<" "<<b<<" "<<c<<" "<<X<<" "<<(stopped?"open":y?"yes":"no")<<" nodes "<<nodes<<" maxdepth "<<maxn<<" blocked "<<cut[0]<<" stuck "<<cut[1]<<" angle "<<cut[2]<<endl;
 return stopped?2:y?1:0;
}
