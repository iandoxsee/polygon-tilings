// Read plantri -ba output. Arguments: number of corners removed,
// lower bound on distinct sizes, and whether translated copies are forbidden.
#include <bits/stdc++.h>
#ifdef NDEBUG
#error Keep assertions enabled.
#endif
using namespace std;
using L = long long;
using T = array<int,3>;
constexpr L M=1000000007;
L inv(L x){
    L y=1;
    for(int i=M-2;i;i/=2,x=x*x%M) if(i%2) y=y*x%M;
    return y;
}

// Three-color the vertices, then two-color faces by their orientation.
void color(const vector<string>& g, vector<T> face[2]){
    int n=g.size();
    vector<int> col(n,-1);
    col[0]=0;
    col[g[0][0]-'a']=1;
    bool change=true;
    while(change){
        change=false;
        for(int i=0;i<n;i++) if(col[i]>=0){
            int degree=g[i].size();
            for(int h=0;h<degree;h++) if(col[g[i][h]-'a']>=0){
                int p=col[g[i][h]-'a'];
                for(int z=0;z<degree;z++){
                    int b=g[i][(h+z)%degree]-'a';
                    if(col[b]<0) change=true;
                    else assert(col[b]==p);
                    col[b]=p;
                    p=3-col[i]-p;
                }
                break;
            }
        }
    }
    for(int i=0;i<n;i++){
        assert(col[i]>=0);
        int degree=g[i].size();
        for(int j=0;j<degree;j++){
            int a=g[i][j]-'a',b=g[i][(j+1)%degree]-'a';
            if(a>i && b>i){
                T tr;
                tr[col[i]]=i;
                tr[col[a]]=a;
                tr[col[b]]=b;
                face[(col[i]+1)%3==col[a]].push_back(tr);
            }
        }
    }
}

// Solve the white-face system simultaneously for all possible exterior roots.
void solve(const vector<T>& A,L m[32][64]){
    int N=A.size(), n=N+2;
    for(int i=0;i<N;i++){
        for(int j:A[i]) m[i][j]=1;
        m[i][n+i]=1;
    }
    m[N][A[0][0]]=m[N+1][A[0][1]]=1;
    for(int i=0;i<n;i++){
        int r=i;
        while(r<n && !m[r][i]) r++;
        assert(r<n);
        if(r!=i) swap(m[i],m[r]);
        L d=inv(m[i][i]);
        for(int j=i;j<n+N;j++) m[i][j]=m[i][j]*d%M;
        for(int j=0;j<n;j++) if(i!=j && m[j][i]){
            L q=m[j][i];
            for(int h=i;h<n+N;h++) m[j][h]=(m[j][h]-m[i][h]*q)%M;
        }
    }
}

int main(int argc,char**argv){
    assert(argc==4);
    int k=atoi(argv[1]),want=atoi(argv[2]),tperf=atoi(argv[3]);
    L maps=0,roots=0,solves=0,admiss=0,reached=0;
    int n;
    string s;
    while(cin>>n>>s){
        maps++;
        assert(6<=n && n<=29);
        int N=n-2;
        vector<string> g;
        istringstream in(s);
        string adjacency;
        while(getline(in,adjacency,',')) g.push_back(adjacency);
        assert(g.size()==n);
        vector<T> face[2];
        color(g,face);
        for(int u:{0,1}){
            auto &A=face[u],&B=face[1-u];
            assert(A.size()==N && B.size()==N);
            vector<int> query;
            for(int r=0;r<N;r++){
                int f=0;
                for(int j:A[r]){
                    f+=(g[j].size()==4);
                }
                if(k==3 && f>0) continue;
                if(k==2 && f==0) continue;
                query.push_back(r);
            }
            if(query.empty()) continue;
            roots+=query.size();
            solves++;
            L m[32][64]={};
            solve(A,m);
            for(int r:query){
                int a[32],corn[32]={};
                bool valid=true;
                for(int j=0;j<N;j++){
                    L z=0;
                    int co=0;
                    for(int p:B[j]){
                        z+=m[p][n+r];
                        for(int x:A[r]) if(x==p) co++;
                    }
                    a[j]=(z%M+M)%M;
                    corn[j]=(co==2);
                    if(!a[j]){valid=false;break;}
                }
                if(!valid) continue;
                admiss++;
                assert(accumulate(corn,corn+N,0)==3);
                for(int mask=0;mask<8;mask++) if(__builtin_popcount(mask)==k){
                    int h=0;
                    set<int> signs,sizes;
                    L sum=0;
                    for(int j=0;j<N;j++){
                        if(corn[j] && (mask>>h++ & 1)){sum+=a[j];continue;}
                        signs.insert(a[j]);
                        sizes.insert(min<L>(a[j],M-a[j]));
                    }
                    if(tperf && signs.size()!=N-k) continue;
                    if(sizes.size()<want) continue;
                    if(k==2 && sum%M!=1) continue;
                    reached++;
                    if(reached<=4)
                        cout<<"candidate "<<n<<" "<<s<<" "<<u<<" "<<r<<" "
                            <<mask<<" sizes "<<sizes.size()<<"\n";
                }
            }
        }
    }
    cout<<"maps "<<maps<<" systems "<<solves<<" roots "<<roots
        <<" nonzero "<<admiss<<" target "<<reached<<endl;
}
