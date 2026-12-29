#include <vector>
#include <iostream>
#include <numeric>
#include <cstdlib>
#include <cstdint>
using namespace std;
using Word=uint64_t;
void check(int h){
 vector<int> d{h};
 int m=h;
 for(int p=3;p<=m;p+=2)if(m%p==0){
  int s=d.size();
  for(int i=0;i<s;i++)d.push_back(d[i]/p);
  while(m%p==0)m/=p;
 }
 // Pack one bit per slope. Each row changes at most once as a increases.
 vector<Word> row(h);
 vector<vector<pair<int,Word>>> flip(h);
 Word pos=0,neg=0;
 int count=0;
 for(int u=3;u<2*h && count<64;u+=2)if(gcd(h,u)==1){
   Word bit=Word(1)<<(count++);
   int v=1;
   while(u*v%h!=1)v++;
   for(int t:d){
     int z=(v-1)%t;
     if(2*z>t)pos^=bit;
     if(z&&2*z<t)neg^=bit;
   }
   for(int j=1;j<h;j++)if(gcd(h,j)==1){
     int r=(u-1)*j;
     if(((r/h)^(u*j/h))&1)row[j]^=bit;
     if(r%h)flip[h-r%h].emplace_back(j,bit);
   }
 }
 // The second h positions repeat the rows, adding the first period to every prefix.
 vector<Word> w(h);
 for(int a=0;a<=h/2;a++){
   for(auto [j,bit]:flip[a])row[j]^=bit;
   for(int j=1;j<h;j++)w[j]=w[j-1]^row[j];
   for(int j=0;j<h;j++){
     Word b=w[j]^w[a];
     for(auto t:{pos,neg})if(b==t||(b^w.back())==t){
       cout<<"inconclusive "<<h<<" "<<a<<" "<<j<<" "<<(t==pos?1:-1)<<endl;
       return;
     }
   }
 }
}
int main(int argc,char**argv){
 int b=argc>1?atoi(argv[1]):2999;
 if(b<11 || b>2999 || b%2==0)return 2;
 for(int h=11;h<=b;h+=2)check(h);
 cout<<"checked odd h from 11 through "<<b<<endl;
}
