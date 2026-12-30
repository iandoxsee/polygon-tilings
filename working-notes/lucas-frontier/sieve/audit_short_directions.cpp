// Audit the transport against direct modular arithmetic at actual prime moduli.
// Ian Doxsee used Astra 6.3 extensively.
#define main directions_main
#include "short-directions.cpp"
#undef main
int main(){
    int total=0;
    for(int L0:{60,120,90,84,132,156}){
        setTests(L0);
        for(int d:{1,2,3,5,6,11,16,36}) for(int q:{317,509,1009}){
            assert(prime(q));
            int r=q%(R*d);
            ll Q=ll(2*L*R)*d+r;
            Lookup table;
            run<true>(Q,d,table);
            W w=0,targetDirect=0;
            for(auto [a,b,bit]:tests)
                if(folded(ll(b)*inv(d*a,q),q))targetDirect^=bit;
            assert(targetDirect==target(Q,d));
            for(int j=0;j<=q/2;j++){
                for(auto [a,b,bit]:tests)
                    if(folded(ll(a)*d*j*inv(b,q),q))w^=bit;
                assert(table.has(w));
                total++;
            }
        }
    }
    cout<<"direct prime-modulus prefix words transported "<<total<<endl;
}
