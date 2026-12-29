// Exact cutoff comparisons for the finite range in deep-digits.md.
// Compile as C++17 with assertions enabled. No input.
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;

int inverse(int a,int n) {
    int b=n,u=1,v=0;
    while (b) {
        int w=a/b;
        a-=w*b; swap(a,b);
        u-=w*v; swap(u,v);
    }
    assert(a==1);
    return (u%n+n)%n;
}

int legendre_bit(int r,int q) {
    int a=1;
    for (int v=r%q,k=(q-1)/2; k; k/=2,v=v*v%q)
        if (k&1) a=a*v%q;
    assert(a==1 || a==q-1);
    return a!=1;
}

int main() {
    int total=0, retained=0;
    for (int n=16;n<=20000;n++) {
        if (n%4==2 || (n%2==0 && n<=30)) continue;
        ++total;
        int x=n,q=0,h=0;
        vector<int> divisors={1};
        for (int p=2;x>1;p++) {
            if (p*p>x) p=x;
            if (x%p) continue;
            int t=divisors.size();
            for (int i=0;i<t;i++) divisors.push_back(divisors[i]*p);
            int a=1;
            while (x%p==0) { x/=p; a*=p; }
            q=p; h=n/a;
        }
        int m=((q+1)%h && (q-1)%h) ? 1 : h;
        int pure=(h==1 && q!=2);
        vector<int> pos={0};
        for (int i=1;2*i<n;i++) if (gcd(i,n)==1) pos.push_back(i);
        for (int e=0;e<=pure;e++) {
            auto target=[&](int r) {
                int t=inverse(r,n);
                int par=n/divisors.back()==2 ? ((r-1)/2)&1 : 0;
                for (int w:divisors) par^=(2*(t%(n/w))>n/w);
                if (e) par^=legendre_bit(r,q);
                return par;
            };
            vector<int> ks(pos.size());
            iota(ks.begin(),ks.end(),0);
            vector<int> seen(2*m);
            seen[1]=1;
            for (int r=3;r<2*n && !ks.empty();r+=2) {
                if (gcd(r,n)!=1) continue;
                int u=r%(2*m),z=seen[u];
                if (!z) { seen[u]=r; continue; }
                // Compare this test with the first in its residue class.
                int par=target(r)^target(z);
                int l=1,count=0;
                for (int k:ks) {
                    while (l<=k) {
                        int i=pos[l++];
                        par^=((r*i/n)^(z*i/n))&1;
                    }
                    if (par==0) ks[count++]=k;
                }
                ks.resize(count);
            }
            for (int k:ks) {
                cout<<"survivor N "<<n<<" e "<<e<<" cutoff "<<pos[k]<<"\n";
                assert(n==23 && e==1 && pos[k]==6);
                ++retained;
            }
        }
    }
    cout<<"conductors "<<total<<" survivors "<<retained<<"\n";
    assert(total==14985 && retained==1);
}
