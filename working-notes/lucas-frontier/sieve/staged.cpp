// Independent, residue-only check of the two-prime sign equation.
// No auxiliary modulus, full prime prefixes or long-step simulation.
#include <cstdlib>
#include <array>
#include <cassert>
#include <cstdint>
#include <numeric>
#include <iostream>
#include <vector>
using namespace std;
constexpr int L=60, R=120;
int mod(int x,int m){ return (x%m+m)%m; }
int fl(int x,int m){ return (x-mod(x,m))/m; }
int inv(int x,int m){
    for(int i=0;i<m;i++) if(mod(i*x-1,m)==0)return i;
    abort();
}
int chi(int z,int q){
    int r=0;
    for(int p : {2,3,5}){
        int t = p==2? (q%8==3 || q%8==5):
                p==3? (q%12==5 || q%12==7): (q%5==2 || q%5==3);
        while(z%p==0){ r^=t; z/=p; }
    }
    assert(z==1);
    return r;
}
struct Test{
    int a,b,fixed[30][120],base[120][120];
    int low[31][120], level[30], cost[30];
    Test(int p,int c,int e,int a,int b):a(a),b(b){
        int q=mod(p*c+e,R)+R;
        int target=(2*mod(-b*inv(q,a),a)>=a)^chi(a*b,q);
        // First prefix with endpoint A and fixed height floor(L*A/q).
        int k=mod((b-a)*inv(q,2*b),2*b);
        for(int m=0;m<30;m++){
            int t=m*a/L;
            int x=target;
            for(int i=1;i<=t;i++){
                int y=mod(i*q*inv(a,b),b);
                x-=fl(fl(i*q,a)-y,b)+(y>0);
            }
            fixed[m][0]=mod(x,2);
            for(int j=1;j<R;j++)
                fixed[m][j]=fixed[m][j-1]^(((k*j+t)/b)&1);
        }
        k=mod((b-c*a)*inv(q,2*b),2*b);
        // Height I held fixed at the upper endpoint.
        for(int i=0;i<2*b;i++){
            base[i][0]=0;
            for(int j=1;j<R;j++)
                base[i][j]=base[i][j-1]^(((k*j+i)/b)&1);
        }
        // Correction below each crossing, with the perturbation frozen.
        for(int v=0;v<=a/2;v++){
            int perturb=e==1?v:-v-1;
            int count=0;
            low[v][0]=0;
            for(int i=1;i<=2*a*b;i++){
                for(int y=0;y<b;y++)if((k*y+i)%b==0)
                    count+=fl(i*p-a*y+perturb,a*b)+(y>0);
                if(i<2*a*b)low[v][i]=mod(count,2);
            }
            // If ab is odd, a period can contribute a one.
            assert(mod(count,2)==(a*b)%2);
        }
        int prev=0,adjust=0;
        for(int m=0;m<30;m++){
            int v=m*a/L;
            if(v!=prev){
                assert(v==prev+1);
                int end=v*c-(e==1);
                adjust^=prefix(prev,end)^prefix(v,end);
            }
            prev=level[m]=v;
            cost[m]=adjust;
        }
    }
    int prefix(int v,int i) const {
        return low[v][i%(2*a*b)]^((a*b%2)*(i/(2*a*b)%2));
    }
    int second(int y,int u,int B) const {
        int i=a*u/L;
        return base[i%(2*b)][B]^prefix(level[y],i)^cost[y];
    }
};
using State=array<int,5>; // two locations, fine index, two endpoint residues
constexpr int stages[]={1,2,4,12,60};
struct Case {
    int q,p0,c0,eps;
    vector<Test> T;
    vector<int> at[5];
    int survivors[5]={};
    Case(int p,int c,int e):q(mod(p*c+e,R)),p0(p),c0(c),eps(e){
        T.reserve(45);
        for(int a=1;a<=L;a++)for(int b=1;b<=L;b++)if(L%a==0&&L%b==0&&gcd(a,b)==1){
            int d=0;
            while(stages[d]%b)d++;
            at[d].push_back(T.size());
            T.emplace_back(p,c,e,a,b);
        }
        assert(T.size()==45);
    }
    // Cross-check the recorded vectors against Euclidean floor sums on
    // actual prefixes of the auxiliary modulus, including their full sign.
    static int direct(int v,int r,int len){
        using ll=int64_t;
        ll a=r%v,m=v,n=len+1,b=0;
        if(a%2==0)a+=v;
        int bit=0;
        while(true){
            bit^=((n*(n-1)/2)&1)&((a/m)&1);
            bit^=(n&1)&((b/m)&1);
            a%=m; b%=m;
            ll z=a*n+b;
            if(z<m)return bit;
            n=z/m; b=z%m;
            swap(a,m);
        }
    }
    void audit(State state,bool matching){
        using ll=int64_t;
        auto [x,y,u,i,j]=state;
        int C=L*R+c0, v=C*(L*R+p0)+eps;
        int l=ll(x)*v/L+1, A=l+mod(i-l,R);
        int z=y*C+mod(u-y*C,L*R);
        l=ll(z)*v/(L*C)+1;
        int B=l+mod(j-l,R);
        assert(ll(L)*A/v==x && ll(L)*B/v==y && ll(L)*C*B/v==z);
        int baseB=direct(v,C,B);
        int common=T[0].second(y,u,B%R);
        int matches=0;
        for(auto& t:T){
            auto frac=[&](int a,int b){
                for(int k=0;k<b;k++)
                    if((a+ll(k)*v)%b==0)return int((a+ll(k)*v)/b);
                abort();
            };
            int r=frac(t.a,t.b);
            int first=direct(v,r,A)^direct(v,r,v/2)^(2*frac(t.b,t.a)>v);
            int second=direct(v,int(ll(C)*r%v),B);
            assert(first==t.fixed[x][i] && second==t.second(y,u,j));
            if(first==(second^baseB))matches++;
            else if(matching)assert(12%t.b!=0);
        }
        if(matching){
            assert((A+B+1+v/2)%2==0);
            assert(matches<45);
        }
        assert(common==baseB);
    }
    void run(){
        for(int i:{0,1,2,3,4,5}){
            int x=mod(p0*i+7*i*i,30),y=mod(c0*i+i,30);
            audit({x,y,mod((p0*89+c0*77)*i,L*R),mod(i*37+p0,R),mod(i*59+c0,R)},false);
        }

        vector<State> rows;
        // Index first-prefix candidates at the integer tests, including -1.
        array<vector<pair<int,int>>,4096> table;
        for(int x=0;x<30;x++)for(int A=0;A<4;A++){
            int w=(A&1)^1^(q%4==3);
            for(int id:at[0]) if(id)w=2*w+T[id].fixed[x][A];
            table.at(w).emplace_back(x,A);
        }
        for(int y=0;y<30;y++)for(int u=0;u<2*R;u++)for(int B=0;B<4;B++){
            int w=B&1;
            int common=T[0].second(y,u,B);
            for(int id:at[0])if(id)w=2*w+(T[id].second(y,u,B)^common);
            for(auto [x,A]:table.at(w))rows.push_back({x,y,u,A,B});
        }
        survivors[0]=rows.size();
        for(int d=1;d<5;d++){
            int old=lcm(4,2*stages[d-1]),now=lcm(4,2*stages[d]);
            vector<State> next;
            for(auto [x,y,z,i,j]:rows)
             for(int u=z;u<R*stages[d];u+=R*lcm(2,stages[d-1]))
              for(int B=j;B<now;B+=old){
                int common=T[0].second(y,u,B);
                for(int A=i;A<now;A+=old){
                    bool match=true;
                    for(int id:at[d]){
                        auto& t=T[id];
                        if(t.fixed[x][A]!=(t.second(y,u,B)^common)){match=false;break;}
                    }
                    if(match)next.push_back({x,y,u,A,B});
                }
              }
            rows.swap(next);
            survivors[d]=rows.size();
            if(d==3)for(auto state:rows)audit(state,true);
        }
    }
};
int main(){
    int count=0,rem[5]={};
    int64_t states[5]={};
    for(int e:{-1,1})for(int p=1;p<R;p+=2)for(int c=2;c<R;c+=4){
        if(gcd(c*p+e,L)!=1)continue;
        Case cs(p,c,e);
        cs.run();
        count++;
        for(int d=0;d<5;d++){
            rem[d]+=cs.survivors[d]!=0;
            states[d]+=cs.survivors[d];
        }
        if(cs.survivors[4])cout<<"survivor "<<e<<" "<<p<<" "<<c<<endl;
    }
    cout<<"initial classes "<<count<<"\n";
    cout<<"denominators dividing, classes, states\n";
    for(int d=0;d<5;d++)cout<<stages[d]<<" "<<rem[d]<<" "<<states[d]<<"\n";
    assert(count==2352 && rem[4]==0);
}
