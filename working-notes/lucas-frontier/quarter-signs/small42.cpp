// Low height tests with an individual bound A per terminal index.
#include <vector>
#include <iostream>
#include <fstream>
#include <numeric>
#include <cassert>
#include <algorithm>
using namespace std;
struct Row { int n, A, twist=1; vector<int> divs={1}; };
struct Field {
    int p;
    vector<int> chi;
    explicit Field(int p): p(p),chi(p,-1) {
        chi[0]=0;
        for(int j=1;j<p;++j) chi[j*j%p]=1;
    }
};
struct Task { int row, flags; };
int main(){
    vector<Row> R;
    ifstream f("small42.csv");
    string line;
    getline(f,line);
    while(getline(f,line)){
        int n=stoi(line);
        if(n<=1000)continue;
        Row a{n,stoi(line.substr(line.find(',')+1))}; int rem=n;
        for(int q=2;q<=rem;++q) if(rem%q==0){
            rem/=q;
            if(rem%q==0)return 2;
            if(n/q<=q+1){
                if(a.twist!=1)return 3;
                a.twist=q;
            }
            int d=a.divs.size();
            for(int i=0;i<d;++i)a.divs.push_back(q*a.divs[i]);
        }
        R.push_back(a);
    }
    if(!f.eof()|| R.size()!=948)return 4;
    vector<Field> fields;
    for(int p=5;p<5000;p+=4){
        bool prime=true;
        for(int q=2;q*q<=p;++q)if(p%q==0)prime=false;
        if(prime)fields.emplace_back(p);
    }
    long long expected=0, checked=0, pairs=0; int maxp=0;
    for(int P=1;P<=110;++P)for(int Q=-3024;Q<=3024;++Q){
        int D=P*P-4*Q;
        if(!Q || !D || P*P==Q || gcd(P,Q)!=1 || Q<=55*P-55*55)continue;
        // The optional loose lower bound is implied by Q>P*A-A^2
        // for roots of modulus below A=55.
        ++pairs;
        vector<Task> todo;
        for(int j=0;j<(int)R.size();++j){
            int A=R[j].A;
            if(P<2*A && abs(Q)<A*A && Q>P*A-A*A)todo.push_back({j,R[j].twist==1?1:3});
        }
        expected+=todo.size();
        for(const auto& F:fields){
            if(todo.empty())break;
            int p=F.p;
            if(Q%p==0 || D%p==0)continue;
            int k=p-F.chi[(D%p+p)%p];
            vector<int> signs(k);
            int u=0,v=1;
            for(int j=0;j<k;++j){
                signs[j]=F.chi[u];
                int next=((P*v-Q*u)%p+p)%p;
                u=v; v=next;
            }
            if(u!=0 || !v)return 5;
            // U_(bk+j) = U_(k+1)^b U_j mod p when U_k=0.
            int w=0;
            for(auto task:todo){
                auto &row=R[task.row]; int val=1;
                for(int j:row.divs){
                    val*=signs[j%k];
                    if(!val)break;
                    if((j/k)%2)val*=F.chi[v];
                }
                if(val==-1) task.flags&=~1;
                if(val*F.chi[row.twist%p]==-1) task.flags&=~2;
                if(task.flags)todo[w++]=task;
                else {++checked;maxp=max(maxp,p);}
            }
            todo.resize(w);
        }
        if(!todo.empty()){
            cerr<<"unresolved "<<P<<" "<<Q<<" "<<R[todo[0].row].n<<" "<<todo[0].flags<<"\n";
            return 6;
        }
    }
    cout<<R.size()<<" indices, "<<pairs<<" coefficient pairs, "<<checked
        <<" checks, largest local test prime "<<maxp<<"\n";
    return checked==expected?0:7;
}
