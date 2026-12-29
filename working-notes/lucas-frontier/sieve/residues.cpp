// Exact necessary-condition screen for the T=1 test with arbitrary residues q modulo p,
// q runs from 2 to (p-1)/2 by reflection. C++17. A collision in a table bucket is always followed.
// The output lists all rows surviving every lift, not just the sampled ones.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <tuple>
#include <vector>
using Word=std::uint64_t;
using Row=std::tuple<int,int,int,int,int>;

bool prime(int n) {
    if(n<2)return false;
    for(int i=2;i*i<=n;++i)if(n%i==0)return false;
    return true;
}

int lift(int l,int p){return l%2?l+p:l;}

void screen(int p, std::vector<Row>& out) {
    int h=p/2, samples=std::min(p-1,64);
    int size=1;
    while(size<4*p)size*=2;
    auto slot=[=](Word x){return int(((x*0x9e3779b97f4a7c15ULL)>>32)&(size-1));};
    // Subtract bit zero from every bit, thereby ignoring a common constant.
    Word used=~Word(0)>>(64-samples);
    auto norm=[=](Word x){return x&1 ? (x^used) : x;};
    std::vector<int> head(size),next(p),inverse(samples);
    std::vector<Word> mask(p),sig(p),target(p);
    for(int i=0;i<samples;++i){
        // Spread tests through the residue interval. The full check below
        // never relies on a heuristic choice of a sufficient sample.
        int u=1+(i*(p-1))/samples;
        int r=lift(u,p);
        int v=1;
        while(v*u%p!=1)++v;
        inverse[i]=v;
        for(int j=0;j<p;++j) {
            mask[j]|=Word((r*j/p)&1)<<i;
            target[j]|=Word(u*j%p>h)<<i;
        }
    }
    for(int d=0;d<=h;++d){
        if(d>0)for(int i=0;i<samples;++i)
            mask[p-(inverse[i]*d%p)]^=Word(1)<<i;
        std::fill(head.begin(),head.end(),-1);
        Word z=target[1];
        for(int B=0;B<p;++B){
            if(B)z^=mask[B];
            sig[B]=norm(z);
            int s=slot(sig[B]);
            next[B]=head[s];
            head[s]=B;
        }
        for(int q=2;q<=h;++q){
            Word val=target[q];
            for(int L=0,j=0;L<=h;++L,j+=q){
                if(j>=p)j-=p;
                if(L)val^=mask[j];
                Word need=norm(val);
                for(int B=head[slot(need)];B!=-1;B=next[B]){
                    if(sig[B]!=need)continue;
                    int fixed=-1;
                    bool good=true;
                    for(int t=1;t<p;++t){
                        int r=lift(t,p),r2=lift(q*t%p,p);
                        int bit=(t>h)^(q*t%p>h);
                        for(int i=1;i<=B;++i)bit^=(r*i+d)/p&1;
                        for(int i=1;i<=L;++i)bit^=(r2*i+d)/p&1;
                        if(fixed==-1)fixed=bit;
                        if(bit!=fixed){good=false;break;}
                    }
                    if(good)out.emplace_back(p,q,d,B,L);
                }
            }
        }
    }
}

int main(int argc,char** argv) {
    int limit=argc==2?std::atoi(argv[1]):2000;
    if(limit<5||limit>10000)return 1;
    std::vector<int> primes;
    for(int q=3;q<=limit;q+=2)if(prime(q))primes.push_back(q);
    std::vector<std::vector<Row>> rows(primes.size());
    #pragma omp parallel for schedule(dynamic)
    for(int i=int(primes.size())-1;i>=1;--i)screen(primes[i],rows[i]);
    for(auto& v:rows)for(auto [p,q,d,B,L]:v)
        std::cout<<p<<" "<<q<<" "<<d<<" "<<B<<" "<<L<<"\n";
}
