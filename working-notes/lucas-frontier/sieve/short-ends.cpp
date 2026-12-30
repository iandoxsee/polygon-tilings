// The same 45 masks as in short-directions.cpp, now with an arbitrary dilation.
// Ian Doxsee used Astra 6.3 extensively.
#define main short_main
#include "short-directions.cpp"
#undef main

bool bad(int r,const vector<int>& offsets,int m){
    ll q=2*L*R+r;
    Lookup table;
    run<true>(q,1,table,target(q,1));
    if(offsets.empty())return table.has(0);
    for(int j=0;j<2*L;j++)for(int s=0;s<m*L;s++){
        bool change=false;
        for(int i:offsets)if(s%(m/i)==0)change=true;
        if(!change) continue;
        W mask=0;
        for(auto [a,b,bit]:tests){
            int k=(2*b-a*inv(q,2*b)%(2*b))%(2*b);
            for(int i:offsets)
                if((2*i*k*j+b+(s*i*a)/(m*L))/(2*b)%2)mask^=bit;
        }
        if(table.has(mask))return true;
    }
    return false;
}
int main(){
    setTests(60);
    for(vector<int> offsets: vector<vector<int>>{{},{1},{1,2},{1,3},{1,3,5},{1,2,3},{1,3,5,7}}){
        int m=1;
        for(int x:offsets)m=lcm(m,x);
        int cnt=0;
        #pragma omp parallel for reduction(+:cnt)
        for(int r=1;r<R;r+=2)if(gcd(r,R)==1&&bad(r,offsets,m))cnt++;
        cout<<"offsets";
        for(int x:offsets)cout<<" "<<x;
        cout<<" failures "<<cnt<<endl;
        if(cnt)return 1;
    }
}
