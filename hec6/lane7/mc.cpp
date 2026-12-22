// min cuts of all 2^t (or listed) patterns on a cube graph, n<=64. caps are int64. For pattern Z: tau in Z -> arc top->x_tau cap w ; else x_tau->0 cap w. Extra mode 1: source {0,top}, sink = pendants (S(AB)).
#include <cstring>
#include <cstdint>
#include <vector>
typedef long long ll; typedef unsigned long long u64;
static ll R[66][66];
static int n1;
static ll aug(int s,int t){ static int pre[66],q[66]; ll tot=0; while(1){ for(int i=0;i<n1;i++)pre[i]=-1; int h=0,k=0;q[k++]=s;pre[s]=s; while(h<k&&pre[t]<0){int u=q[h++];for(int v=0;v<n1;v++)if(pre[v]<0&&R[u][v]>0){pre[v]=u;q[k++]=v;}} if(pre[t]<0)break; ll f=1LL<<62; for(int v=t;v!=s;v=pre[v]) if(R[pre[v]][v]<f)f=R[pre[v]][v]; for(int v=t;v!=s;v=pre[v]){R[pre[v]][v]-=f;R[v][pre[v]]+=f;} tot+=f;} return tot;}
static u64 reach(int s){u64 m=1ULL<<s;int q[66],h=0,k=0;q[k++]=s;while(h<k){int u=q[h++];for(int v=0;v<n1;v++)if(!(v<64&&(m>>v&1))&&R[u][v]>0){m|=1ULL<<v;q[k++]=v;}}return m;}
extern "C" void cuts(int n,int E,const int*a,const int*b,const ll*c,int t,const int*lab,const ll*w,int nz,const int*Zs,ll*val,u64*mask){
  for(int k=0;k<nz;k++){ n1=n; memset(R,0,sizeof R); for(int e=0;e<E;e++){R[a[e]][b[e]]+=c[e];R[b[e]][a[e]]+=c[e];}
    int Z=Zs[k]; for(int i=0;i<t;i++){ if(Z>>i&1)R[n-1][lab[i]]+=w[i]; else R[lab[i]][0]+=w[i]; }
    val[k]=aug(n-1,0); mask[k]=reach(n-1);} }
extern "C" ll abcut(int n,int E,const int*a,const int*b,const ll*c,int t,const int*lab,const ll*w,u64*mask){ // n<=62: merged source node 0 (0 and n-1 merged), sink n
  n1=n+1; memset(R,0,sizeof R); auto f=[&](int x){return x==n-1?0:x;}; for(int e=0;e<E;e++){int x=f(a[e]),y=f(b[e]); if(x!=y){R[x][y]+=c[e];R[y][x]+=c[e];}} for(int i=0;i<t;i++)R[f(lab[i])][n]+=w[i]; ll v=aug(0,n); u64 m=0; // reach without node n overflow
  {std::vector<char> s(n1,0);std::vector<int>q{0};s[0]=1;for(size_t h=0;h<q.size();h++)for(int y=0;y<n;y++)if(!s[y]&&R[q[h]][y]>0){s[y]=1;q.push_back(y);}for(int y=0;y<n;y++)if(s[y])m|=1ULL<<y;} m|=1ULL<<(n-1); *mask=m; return v;}
