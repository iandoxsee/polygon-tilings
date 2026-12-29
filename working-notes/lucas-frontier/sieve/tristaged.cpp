// Independent check by crossing counts for 3pq. No auxiliary moduli.
#include <algorithm>
#include <numeric>
#include <iostream>
#include <array>
#include <vector>
#include <cassert>
#include <cstdlib>
using namespace std;
int mod(int x,int m){return (x%m+m)%m;}
int fl(int x,int m){return (x-mod(x,m))/m;}
int inv(int x,int m){
    for(int i=0;i<m;i++)if(mod(x*i-1,m)==0)return i;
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
using State=array<int,5>;
template<int L>
struct Test{
    static constexpr int M=3*L/2;
    int a,b;
    unsigned char fixed[M][6*L],base[2*L][6*L],low[M+1][2*L],level[M],cost[M];
    Test(int p,int c,int e,int a,int b):a(a),b(b){
        int q=mod(3*p*c+e,6*L)+6*L;
        int target=(2*mod(-b*inv(q,a),a)>=a)^chi(a*b,q);
        int k=mod((3*b-a)*inv(q,6*b),6*b);
        int prev=0,adjust=target;
        for(int x=0;x<M;x++){
            int t=x*a/L;
            if(t!=prev){
                for(int y=1;y<3*b;y++)if(y%3 && (k*y+t)%(3*b)==0)
                    adjust^=mod(fl(t*q-1-a*y,3*a*b)+1,2);
            }
            prev=t;
            fixed[x][0]=adjust;
            for(int j=1;j<6*b;j++)
                fixed[x][j]=fixed[x][j-1]^((j%3!=0)&((k*j+t)/(3*b)));
        }
        k=mod((b-c*a)*inv(q,2*b),2*b);
        for(int i=0;i<2*b;i++){
            base[i][0]=0;
            for(int j=1;j<6*b;j++)
                base[i][j]=base[i][j-1]^((j%3!=0)&((k*j+i)/b));
        }
        for(int v=0;v<=3*a/2;v++){
            int perturb=e==1?v:-v-1;
            int count=0;
            low[v][0]=0;
            for(int i=1;i<=2*a*b;i++){
                for(int y=1;y<3*b;y++)if(y%3 && (k*y+i)%b==0)
                    count+=fl(3*i*p-a*y+perturb,3*a*b)+1;
                if(i<2*a*b)low[v][i]=mod(count,2);
            }
            assert(mod(count,2)==0);
        }
        prev=adjust=0;
        for(int m=0;m<M;m++){
            int v=m*a/L;
            if(v!=prev){
                assert(v==prev+1);
                int end=v*c-(e==-1);
                adjust^=prefix(prev,end)^prefix(v,end);
            }
            prev=level[m]=v;
            cost[m]=adjust;
        }
    }
    int prefix(int v,int i) const {return low[v][i%(2*a*b)];}
    int first(int x,int A) const {return fixed[x][A%(6*b)];}
    int second(int y,int u,int B) const {
        int i=a*u/L;
        return base[i%(2*b)][B%(6*b)]^prefix(level[y],i)^cost[y];
    }
};
constexpr int stages[]={1,2,4,12,60};
template<int L>
struct Case{
    vector<Test<L>> T;
    int q;
    vector<int> at[5];
    Case(int p,int c,int e):q(mod(3*p*c+e,6*L)){
        T.reserve(L==60?45:63);
        for(int a=1;a<=L;a++)for(int b=1;b<=L;b++)if(L%a==0&&L%b==0&&gcd(a,b)==1){
            int d=0;
            if(L==60)while(stages[d]%b)d++;
            at[d].push_back(T.size());
            T.emplace_back(p,c,e,a,b);
        }
        assert(T.size()==(L==60?45:63));
    }
    int sign(int x,int A){return (A-A/3-x/L)&1;}
    bool passes(int x,int y,int u,int A,int B,int d){
        if((sign(x,A)^sign(y,B))!=(q%4==1))return false;
        int common=T[0].first(x,A)^T[0].second(y,u,B);
        for(int id:at[d]){
            auto& t=T[id];
            if(t.first(x,A)!=(t.second(y,u,B)^common))return false;
        }
        return true;
    }
    vector<State> run(long long* states,int* rem){
        vector<State> rows;
        array<vector<pair<int,int>>,4096> table;
        for(int x=0;x<90;x++)for(int A=0;A<6;A++){
            int w=sign(x,A)^(q%4==1);
            int common=T[0].first(x,A);
            for(int id:at[0])if(id)w=2*w+(T[id].first(x,A)^common);
            table.at(w).emplace_back(x,A);
        }
        for(int y=0;y<90;y++)for(int u=0;u<120;u++)for(int B=0;B<6;B++){
            int w=sign(y,B);
            int common=T[0].second(y,u,B);
            for(int id:at[0])if(id)w=2*w+(T[id].second(y,u,B)^common);
            for(auto [x,A]:table.at(w))rows.push_back({x,y,u,A,B});
        }
        states[0]+=rows.size(); rem[0]+=!rows.empty();
        for(int d=1;d<5;d++){
            int old=stages[d-1],now=stages[d];
            vector<State> next;
            for(auto [x,y,z,i,j]:rows)
             for(int u=z;u<120*now;u+=120*old)
              for(int B=j;B<6*now;B+=6*old)
               for(int A=i;A<6*now;A+=6*old)
                if(passes(x,y,u,A,B,d))next.push_back({x,y,u,A,B});
            rows.swap(next);
            states[d]+=rows.size(); rem[d]+=!rows.empty();
        }
        return rows;
    }
};
int main(){
    int count=0,rem[5]={};
    long long states[5]={},refined=0,survivors=0;
    for(int e:{-1,1})for(int p=1;p<120;p+=2)for(int c=2;c<120;c+=4){
        if(gcd(3*c*p+e,60)!=1||p%3==0)continue;
        Case<60> cs(p,c,e);
        auto rows=cs.run(states,rem);
        if(!rows.empty()){
            cout<<"refine "<<e<<" "<<c<<" "<<p<<" rows "<<rows.size()<<endl;
            for(int P:{p,p+120})for(int C:{c,c+120}){
                Case<120> lift(P,C,e);
                for(auto [x,y,z,i,j]:rows)
                 for(int X:{2*x,2*x+1})for(int Y:{2*y,2*y+1})
                  for(int u:{2*z,2*z+1,2*z+14400,2*z+14401})
                   for(int B:{j,j+360})for(int A:{i,i+360}){
                    refined++;
                    survivors+=lift.passes(X,Y,u,A,B,0);
                   }
            }
        }
        count++;
    }
    cout<<"initial classes "<<count<<"\n";
    cout<<"denominators dividing, classes, states\n";
    for(int d=0;d<5;d++)cout<<stages[d]<<" "<<rem[d]<<" "<<states[d]<<"\n";
    cout<<"lifted states "<<refined<<", survivors "<<survivors<<endl;
    assert(count==2016 && states[4]==8640 && refined==2211840 && survivors==0);
}
