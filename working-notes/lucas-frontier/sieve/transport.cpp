#include <cstdlib>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <unordered_set>
using namespace std;
using Word=uint64_t;
using ll=int64_t;
constexpr int L=60, R=2*L;
constexpr Word all=(Word(1)<<45)-1;
int inverse(ll x,int m) {
    for(int i=0;i<m;i++) if((x*i-1)%m==0) return i;
    abort();
}
struct Test { int a,b; Word bit; };
vector<Test> makeTests() {
    // Bit zero is the test at -1. The 1/1 term toggles all other bits
    // to subtract the common floor sum at the initial multiplier.
    vector<Test> out;
    for(int a=1;a<=L;a++) for(int b=1;b<=L;b++)
        if(L%a==0 && L%b==0 && gcd(a,b)==1)
            out.push_back({a,b,out.empty()?all-1:Word(1)<<out.size()});
    assert(out.size()==45);
    return out;
}
const auto tests=makeTests();
struct Lookup {
    unordered_set<Word> data;
    array<Word,16384> bits{};
    static unsigned hashKey(Word w) {return (w*0x9e3779b97f4a7c15ULL)>>44;}
    void add(Word w){
        data.insert(w);
        unsigned j=hashKey(w);
        bits[j/64]|=Word(1)<<(j%64);
    }
    bool has(Word w) const{
        unsigned j=hashKey(w);
        return ((bits[j/64]>>(j%64))&1) && data.count(w);
    }
};
// Enumerate bits of actual prefixes. For each j use the block s=floor(L*step*j/q).
// At fixed s the summands have period R and a whole period has zero sum.
template<bool store>
Word run(ll q,int step,Lookup& table,Word extra=0) {
    array<Word,R> signs;
    signs.fill(1); // -1 gives a one at every nonzero position
    struct Toggle { int a,b,k; Word bit; };
    vector<Toggle> changes[L];
    for(auto [a,b,bit]:tests) {
        int k=ll(b-step*a)*inverse(q,2*b)%(2*b);
        if(k<0) k+=2*b;
        for(int j=0;j<R;j++) if((k*j/b)&1)signs[j]^=bit;
        for(int s=0;s<L;s+=L/a) changes[s].push_back({a,b,k,bit});
    }
    Word v=0;
    int blocks=L*step/2, start=0;
    for(int s=0;s<blocks;s++){
        if(s) for(auto [a,b,k,bit]:changes[s%L]){
            int z=s*a/L;
            int d=gcd(k,b);
            if(z%d) continue;
            int gap=b/d;
            int j=ll((gap-z/d%gap)%gap)*inverse(k/d,gap)%gap;
            for(;j<R;j+=gap) signs[j]^=bit;
        }
        int end=q*(s+1)/(L*step);
        assert(end-start>=R);
        Word w=v, next=v;
        int rem=(end-start)%R;
        for(int i=1;i<=R;i++){
            w^=signs[(start+i)%R];
            if(i==rem)next=w;
            if constexpr(store) table.add(w);
            else if(table.has(w^extra))return 1;
        }
        assert(w==v);
        v=next;
        start=end;
    }
    assert(start==q/2);
    return store?v:0;
}
bool collision(int c,int p,int e) {
    int step=2*L*L+c;
    ll q=ll(step)*(2*L*L+p)+e;
    Lookup table;
    Word full=run<true>(q,1,table);
    // Check the full vector separately by the supplementary laws and reciprocity.
    Word check=(q%4==3);
    for(auto [a,b,bit]:tests){
        int value=a*b, parity=0;
        for(int r:{2,3,5}){
            int neg = r==2 ? (q%8==3 || q%8==5) :
                      r==3 ? (q%12==5 || q%12==7) : (q%5==2 || q%5==3);
            while(value%r==0){value/=r; parity^=neg;}
        }
        assert(value==1);
        if(parity)check^=bit;
    }
    assert(check==full);
    Word target=1;
    for(auto [a,b,bit]:tests) if(a!=1){
        int t=(a-(b*inverse(q,a))%a)%a;
        ll x=(b+q*t)/a;
        if(2*x>q)target^=bit;
    }
    return run<false>(q,step,table,target^full);
}
int main(){
    int count=0,open=0;
    #pragma omp parallel for collapse(3) reduction(+:count,open) schedule(dynamic)
    for(int e=-1;e<=1;e+=2)for(int c=2;c<R;c+=4)for(int p=1;p<R;p+=2){
        if(gcd(c*p+e,L)!=1)continue;
        count++;
        if(collision(c,p,e)){
            open++;
            #pragma omp critical
            cout<<"unresolved "<<e<<" "<<c<<" "<<p<<endl;
        }
    }
    assert(count==2352 && open==0);
    cout<<"cases "<<count<<" unresolved "<<open<<endl;
}
