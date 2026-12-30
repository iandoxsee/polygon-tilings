// Reflection row scan. Ian Doxsee used Astra 6.3 extensively.
// g++ -O3 -std=c++17 reflection_scan.cpp -o reflection_scan
// ./reflection_scan
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U = uint64_t;

// Sum floor((a*i+b)/m) over 0 <= i < n modulo two.
// For reduced a,b, transpose the lattice points under the line.
// The parity of n(n-1)/2 is bit one of n.
int floors(U n, U m, U a, U b) {
    U ans=0;
    while (true) {
        ans ^= (n>>1) & (a/m);
        ans ^= n & (b/m);
        a %= m;
        b %= m;
        U y=a*n+b;
        if (y<m) return ans & 1;
        n=y/m;
        b=y%m;
        swap(m,a);
    }
}

int dot(int n, U u) {
    if (n==1) return 0;
    auto progression = [n,u](int lo,int hi,int t) {
        int i=lo+(t-lo%4+4)%4;
        if (i>hi) return 0;
        int count=(hi-i)/4+1;
        return floors(count,n,4*u,i*u) ^ floors(count,n,12*u,3*i*u);
    };
    int s=n/3;
    int low=n%3==1 ? 1 : 3;
    int high=n%12==1 ? 2 : n%12==5 ? 0 : n%12==7 ? 3 : 1;
    return progression(1,s,low) ^ progression(s+1,n/2,high)
                                ^ progression(s+1,n/2,high+1);
}

int comparison(int n,int k) {
    U x=1, y=(n+1)/2;
    for (int i=0;i<k;i++) {
        x=x*2%n;
        y=(y+(y&1)*n)/2;
    }
    return dot(n,x) ^ dot(n,y);
}

int main() {
    constexpr int limit=20000000, max_k=26, cached=10;
    vector<int> largest(limit+1), count(max_k+2);
    for (int j=5;j<=limit;j+=2)
        if (j%3 && !largest[j])
            for (int i=j;i<=limit;i+=2*j) largest[i]=j;

    // b_k + b_(k+1) has period 12*2^(k+1) by the shift proof.
    // Set cached=0 to recompute the early entries directly.
    vector<vector<int>> tables(cached+1);
    for (int k=1;k<=cached;k++) {
        int period=24<<k;
        tables[k].resize(period);
        for (int j=1;j<period;j+=2)
            if (j%3) tables[k][j]=comparison(j,k);
    }

    // Eight distinct primes >= 5 already have product > limit.
    array<int,128> ds{1};
    int tested=0;
    for (int n=35;n<=limit;n+=2) {
        if (n%3==0 || largest[n]==n) continue;
        int len=1;
        for (int v=n;v>1;) {
            int q=largest[v];
            v/=q;
            if (v%q==0) {len=0;break;}
            for (int i=0;i<len;i++) ds[i+len]=ds[i]*q;
            len*=2;
        }
        if (!len) continue;
        tested++;
        int k;
        for (k=1;k<=max_k;k++) {
            int bit=0;
            for (int t=0;t<len;t++)
                bit ^= k<=cached ? tables[k][ds[t]%(24<<k)] : comparison(ds[t],k);
            if (bit) break;
        }
        count[k]++;
        if (k==max_k) cout<<"Last round: "<<n<<'\n';
        if (k>max_k) cout<<"Unresolved: "<<n<<'\n';
    }
    for (int i=1;i<=max_k;i++) cout<<"t_"<<i+1<<": "<<count[i]<<'\n';
    cout<<"Tested "<<tested<<", unresolved "<<count[max_k+1]<<'\n';
    return count[max_k+1] || tested!=4808665 || count[max_k]!=1;
}
