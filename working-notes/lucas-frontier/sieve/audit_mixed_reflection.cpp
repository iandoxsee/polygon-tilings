// Exact checks for mixed-reflection.md. C++17, assertions enabled.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using std::gcd;
using std::vector;

bool eligible(int m) {
    int count=0;
    for (int p=3; p*p<=m; p+=2) {
        if (m%p) continue;
        ++count;
        m/=p;
        if (m%p==0) return false;
    }
    return (count+(m>1)>=2);
}

int inverse(int x,int n) {
    int a=n,b=x,u=0,v=1;
    while (b) {
        int q=a/b;
        a-=q*b; u-=q*v;
        std::swap(a,b); std::swap(u,v);
    }
    assert(a==1);
    return (u%n+n)%n;
}

int prefix_test(int m,vector<int> const& units) {
    // Prefix lengths counted in units. Odd lengths fail the test with -1.
    vector<int> remain;
    for (int i=2; i<int(units.size()); i+=2) remain.push_back(i);
    auto rlist=units;
    std::shuffle(rlist.begin(), rlist.end(), std::mt19937(m));
    int tested=0;
    for (int r:rlist) {
        if (remain.empty()) break;
        ++tested;
        int prev=0,parity=0;
        vector<int> keep;
        for (int i:remain) {
            while (prev<i) parity^=(r*units[prev++]/(4*m))&1;
            if (!parity) keep.push_back(i);
        }
        remain.swap(keep);
    }
    assert(remain.empty());
    return tested;
}

void differences(int m,vector<int> const& units) {
    // All shifts are even modulo 2m. We store them divided by 2.
    vector<int> zeros,ones;
    int total=0, j=1;
    for (int t:units) {
        while (j<2*t) {
            total+=(gcd(j,m)==1);
            j+=2;
        }
        int x=inverse(t,2*m);
        assert(t*x%(2*m)==1);
        if (total&1) ones.push_back(x);
        else zeros.push_back(x);
    }
    vector<bool> need(m,false);
    int count=0;
    for (int a=1; a<m; ++a) {
        need[a]=true; ++count;
    }
    for (int x:ones) {
        for (int y:zeros) {
            int a=(x-y+2*m)/2%m;
            if (need[a]) {
                --count;
                need[a]=false;
            }
        }
        if (!count) break;
    }
    if (count) {
        assert(m==15 || m==21 || m==39 || m==57);
        for (int a=1;a<m;++a) if (need[a]) assert(gcd(a,m)==1);
    }
}

void squarefree(int m) {
    for (int B=8;B<16*m;B*=2) {
        int n=B*m;
        // By the lower test only multiples of 2m need checking.
        vector<int> remain;
        for (int k=0; k<=n/2; k+=2*m) remain.push_back(k);
        for (int r=1; r<n && !remain.empty(); r+=2) if (gcd(r,n)==1) {
            int parity=0, j=1;
            long long x=inverse(r,n);
            for (int d=1;d<=m;++d) if (m%d==0) {
                long long t=4*(d*x%n);
                parity^=(n<t && t<3*n);
            }
            vector<int> keep;
            for (int k:remain) {
                while (j<k) {
                    if (gcd(j,m)==1) parity^=(1LL*r*j/n)&1;
                    j+=2;
                }
                if (!parity) keep.push_back(k);
            }
            remain.swap(keep);
        }
        assert(remain.empty());
    }
}

// Every possible largest returning prime also has to pass a lower q test.
bool prime(int q) {
    for (int p=2;p*p<=q;++p) if (q%p==0) return false;
    return q>=2;
}

int returns() {
    int count=0;
    for (int q=5;q<=10000/3;q+=2) if (prime(q) && (q%8==1 || q%8==7)) {
        for (int h=3; h<q && h*q<=10000; h+=2) {
            if ((q-1)%(4*h) && (q+1)%(4*h)) continue;
            ++count;
            int m=h*q;
            vector<int> ks(m+1);
            std::iota(ks.begin(),ks.end(),0);
            for (int r=3;r<2*q && !ks.empty();r+=2) if (r!=q) {
                int parity=0, j=1;
                for (int i=1;i<=q/2;++i) parity^=(r*i/q)%2;
                vector<int> keep;
                for (int k:ks) {
                    while (j<=k) {
                        if (gcd(j,m)==1) parity^=(r*j/q+j/q)%2;
                        j+=2;
                    }
                    if (!parity) keep.push_back(k);
                }
                ks.swap(keep);
            }
            assert(ks.empty());
        }
    }
    return count;
}

int main() {
#ifdef NDEBUG
#error Assertions required
#endif
    int checked=0, largest=0;
    for (int m=15;m<=10000;m+=2) if (eligible(m)) {
        vector<int> units;
        for (int j=1;j<2*m;j+=2) if (gcd(j,m)==1) units.push_back(j);
        largest=std::max(largest,prefix_test(m,units));
        differences(m,units);
        ++checked;
    }
    for (int m: {15,21,39,57}) squarefree(m);
    std::cout<<"return pairs "<<returns()<<"\n";
    std::cout<<"radicals checked "<<checked<<"\nmax prefix rows "<<largest<<"\n";
}
