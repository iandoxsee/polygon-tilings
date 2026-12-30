// Local point columns for orbit_descent.py. Compile with -O3 -std=c++17 -mpclmul.
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <random>
#include <wmmintrin.h>
using namespace std;
int p,d,f,g;
constexpr int W=8;
struct A{
    uint64_t v[W]{};
    void flip(int i){ v[i/64]^=1ULL<<(i%64); }
    bool get(int i) const {return (v[i/64]>>(i%64))&1;}
    bool zero() const {uint64_t a=0; for(auto t:v)a|=t;return !a;}
    A operator+(const A& b)const{
        A c;
        for(int i=0;i<W;++i)c.v[i]=v[i]^b.v[i];
        return c;
    }
    A operator*(const A& b)const{
        uint64_t r[2*W+1]={};
        for(int i=0;i<W;i++)for(int j=0;j<W;j++){
            auto t=_mm_clmulepi64_si128(_mm_cvtsi64_si128(v[i]),_mm_cvtsi64_si128(b.v[j]),0);
            _mm_storeu_si128((__m128i*)(r+i+j),_mm_xor_si128(t,_mm_loadu_si128((__m128i*)(r+i+j))));
        }
        A o;
        for(int i=0;i<=p/64;i++)o.v[i]=r[i]^(r[i+p/64]>>(p%64))^(r[i+p/64+1]<<(64-p%64));
        o.v[p/64]&=(1ULL<<(p%64))-1;
        return o;
    }
    A sq() const {return (*this)*(*this);}
    A inv()const{
        A b=*this;
        for(int j=1;j<f-1;j++)b=b.sq()*(*this);
        return b.sq();
    }
    A root()const{
        A b;
        for(int i=1;i<=d;i++)if(get(2*i)){b.flip(i);b.flip(p-i);}
        return b;
    }
    void read(){assert(fread(v,8,W,stdin)==W);}
    void write(){A a=*this;a.v[d/64]&=(1ULL<<((d%64)+1))-1;assert(fwrite(a.v,8,(d+64)/64,stdout)==(size_t)(d+64)/64);}
};
int main(int argc,char** argv){
    assert(argc==6);p=atoi(argv[1]);d=p/2;f=atoi(argv[2]);g=atoi(argv[3]);
    int count=atoi(argv[4]),seed=atoi(argv[5]),m=2*g+1;
    assert(p<=499 && g<30);
    A E[60],de[60],D[60],pre[60],b[61],one;
    for(int i=1;i<p;i++)one.flip(i);
    for(int i=0;i<m;i++)E[i].read();
    for(int i=0;i<m;i++)de[i].read();
    mt19937_64 gen(seed);
    while(count){
        A x;
        for(int i=1;i<=d;i++)if(gen()&1){x.flip(i);x.flip(p-i);}
        b[0]=one;
        for(int i=0;i<m;i++)b[i+1]=b[i]*(x+E[i]);
        A w=b[m].inv(),sum,tot;
        if(!(w*b[m]+one).zero())continue;
        for(int i=m-1;i>=0;i--){
            D[i]=w*b[i];w=w*(x+E[i]);sum=sum+D[i];
            A z=D[i]*E[i];
            pre[i]=z+z.sq()*de[i];tot=tot+pre[i];
        }
        A inv=sum.inv();
        if(!(inv*sum+one).zero())continue;
        A shift=tot*inv.sq(),t=b[m].root()*(b[m].inv()*inv);
        assert((t.sq()*b[m]*sum.sq()+one).zero());
        x.write();
        for(int i=0;i<g;i++){t.write();t=t*x;}
        A z;
        for(int i=0;i<m;i++){
            A a=pre[i]+shift*D[i].sq();
            z=z+a;a.write();
        }
        assert(z.zero());
        count--;
    }
}
