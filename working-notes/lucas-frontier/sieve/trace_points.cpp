// Independent local columns using the power basis in the trace eta.
// Compile with g++ -std=c++17 -O3 -mpclmul trace_points.cpp -o trace_points.
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <wmmintrin.h>

using Word = uint64_t;
static int degree,extension,genus,nwords;

struct Field {
    Word a[4]{};
    bool bit(int n) const {return a[n/64]>>(n%64)&1;}
    void flip(int n) {a[n/64]^=Word(1)<<(n%64);}
    bool zero() const {return (a[0]|a[1]|a[2]|a[3])==0;}
    Field operator+(const Field& b) const {
        Field c;
        for(int i=0;i<4;++i)c.a[i]=a[i]^b.a[i];
        return c;
    }
    Field operator*(const Field& b) const;
    Field square() const {return *this * *this;}
    Field inverse() const{
        Field x=*this;
        for(int i=2;i<extension;i++)x=x.square()*(*this);
        return x.square();
    }
    Field root() const{
        Field x=*this;
        for(int i=1;i<extension;i++)x=x.square();
        return x;
    }
    void read(){if(fread(a,8,4,stdin)!=4) std::abort();}
    void write()const{if(fwrite(a,8,nwords,stdout)!=(size_t)nwords)std::abort();}
};
static const Field One{{1,0,0,0}};
static Field reduction[64][256];

Field Field::operator*(const Field& b)const{
    Word raw[8]{};
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        __m128i p=_mm_clmulepi64_si128(_mm_cvtsi64_si128(a[i]),_mm_cvtsi64_si128(b.a[j]),0);
        raw[i+j]^=_mm_cvtsi128_si64(p);
        raw[i+j+1]^=_mm_cvtsi128_si64(_mm_srli_si128(p,8));
    }
    Field out{{raw[0],raw[1],raw[2],raw[3]}};
    for(int i=degree/8;i<64;i++){
        int byte=(raw[i/8]>>(8*(i%8)))&255;
        out=out+reduction[i][byte];
    }
    return out;
}

static void init(){
    Field f,x=One;
    f.read();assert(f.bit(degree));
    for(int i=0;i<512;i++){
        Field cur=x;
        if(i<256)cur.flip(i);
        for(int j=0;j<(1<<(i%8));j++)
            reduction[i/8][j+(1<<(i%8))]=reduction[i/8][j]+cur;
        for(int j=3;j>=0;j--)x.a[j]=(x.a[j]<<1)|(j==0?0:x.a[j-1]>>63);
        if(x.bit(degree))x=x+f;
    }
}

// Arithmetic mod 4 on (a, (sigma(a)-a^2)/2).
struct Lift {
    Field v,n;
    Lift operator*(const Lift& b)const{return {v*b.v,v.square()*b.n+n*b.v.square()};}
    Lift sub(const Lift& b)const{return {v+b.v,n+b.n+(v+b.v)*b.v};}
};

int main(int argc,char** argv){
    assert(argc==6);
    degree=atoi(argv[1]);extension=atoi(argv[2]);genus=atoi(argv[3]);
    int count=atoi(argv[4]),m=2*genus+1;
    std::mt19937_64 gen(atoi(argv[5]));
    assert(degree>1 && degree<256 && m<60);
    nwords=(degree+63)/64;
    init();
    Lift E[60],D[60];
    Field prefix[61];
    for(int i=0;i<m;i++){E[i].v.read();E[i].n.read();}
    while(count){
        Lift X{};
        for(int j=0;j<degree;j++)if(gen()>>63)X.v.flip(j);
        Lift F{One,Field{}};
        Field fp{};
        for(int i=0;i<m;i++){
            D[i]=X.sub(E[i]);
            prefix[i]=F.v;
            fp=fp*D[i].v+F.v;
            F=F*D[i];
        }
        Field inv=F.v.inverse(),di=fp.inverse();
        if(!(inv*F.v+One).zero() || !(di*fp+One).zero())continue;
        X.n=F.n*di.square();
        Field y=F.v.root();
        assert((y.square()+F.v).zero());
        Field t=y*di;
        X.v.write();
        for(int i=0;i<genus;i++){t.write();t=t*X.v;}
        Field k[60],sum{};
        for(int i=m-1;i>=0;i--){
            Field z=inv*prefix[i];
            inv=inv*D[i].v;
            k[i]=X.sub(E[i]).n*z.square();
            sum=sum+k[i];
        }
        assert(sum.zero());
        for(int i=0;i<m;i++)k[i].write();
        count--;
    }
}
