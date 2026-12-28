// g++ -O3 -std=c++17 cyclo-check.cpp -o cyclo-check && ./cyclo-check
// Direct homogeneous cyclotomic test. No Pell tables or period assumptions.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Big = __uint128_t;
constexpr int P[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53};
constexpr int E[]={15,6,4,3,3,3,3,2,2,2,1,1,1,1,1,1};
struct Term {int8_t order, sign;};
struct Field {
    int l, period;
    vector<int> chi;
    vector<Term> base, a, b;
    Field(int p,int root):l(p),chi(l,-1) {
        chi[0]=0;
        for(int i=1;i<l;i++) chi[i*i%l]=1;
        int g=l-(root+1)*(root+1)%l;
        int x=1;
        do {
            base.push_back({int8_t(x==1),int8_t(x==1?1:chi[x-1])});
            x=x*g%l;
        } while(x!=1);
        period=base.size();
        b.resize(period);
    }
    // Entry j describes the leading term of Phi_r(g^j (1+T)).
    void build(int mask) {
        a=base;
        for(int i=0;i<16;i++) if(mask>>i&1){
            int p=P[i];
            for(int j=0;j<period;j++){
                Term u=a[j*p%period], v=a[j];
                int ord=u.order-v.order;
                if(ord<0||ord>1)throw logic_error("multiplicity");
                b[j]={int8_t(ord),int8_t(u.sign*v.sign*(u.order?chi[p]:1))};
            }
            swap(a,b);
        }
    }
};
bool prime(int n){
    for(int i=2;i*i<=n;i++)if(n%i==0)return false;
    return true;
}
int main(){
    vector<Field> fields;
    for(int l=59;l<4000;l+=2)if(prime(l))
        for(int s=1;s<l;s++)if(s*s%l==2){fields.emplace_back(l,s);break;}
    sort(fields.begin(),fields.end(),[](const Field& a,const Field& b){
        return make_pair(a.period,a.l)<make_pair(b.period,b.l);
    });
    array<long long,17> num{},extra{},expect{1};
    for(int e:E)for(int i=16;i>0;i--)expect[i]+=e*expect[i-1];
    long long total=0,second=0;
    int peak=0;
    vector<Big> v;
    for(int mask=1;mask<65536;mask++){
        v.assign(1,1);
        int q=1,k=0;
        Big rad=1;
        for(int i=0;i<16;i++)if(mask>>i&1){
            ++k;
            q=P[i];
            rad*=q;
            int size=v.size();
            for(int e=1;e<E[i];e++)
                for(int j=0;j<size;j++){
                    Big w=v[(e-1)*size+j];
                    if(w>~Big(0)/q)throw overflow_error("exponent");
                    v.push_back(w*q);
                }
        }
        bool both=k>1 && k<=4 && ((q+1)%(rad/q)==0||(q-1)%(rad/q)==0);
        size_t used=0;
        for(Big w:v){
            if(w==1 && (rad==2||rad==7||rad==30))continue;
            num[k]++;
            extra[k]+=both;
            int todo=1+both;
            for(size_t i=0;todo;i++){
                Field& f=fields.at(i);
                if(i==used){f.build(mask);used++;}
                Term t=f.a[w%f.period];
                if(t.order)continue;
                if((todo&1)&&t.sign*f.chi[q==2?2:1]<0)todo-=1;
                if((todo&2)&&t.sign*f.chi[q]<0)todo-=2;
                if(!todo)peak=max(peak,f.l);
            }
        }
    }
    expect[0]--; // empty support
    expect[1]-=2;
    expect[3]--;
    if(expect!=num)throw logic_error("coverage");
    for(int k=1;k<=16;k++){total+=num[k];second+=extra[k];}
    cout<<"orders "<<total<<" extra "<<second<<" max final prime "<<peak<<"\n";
    if(total!=247726076||second!=6093)throw logic_error("totals");
}
