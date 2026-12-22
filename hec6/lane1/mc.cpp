// all-region min cuts by Dinic on dense small graphs (double capacities)
#include <vector>
#include <cstring>
#include <algorithm>
#include <cmath>
using namespace std;
static int n; static double C[700][700]; static int lev[700],itx[700];
static const double EPS=1e-9;
static bool bfs(int s,int t){memset(lev,-1,sizeof(lev));int q[700],h=0,e=0;q[e++]=s;lev[s]=0;while(h<e){int u=q[h++];for(int v=0;v<n;v++)if(lev[v]<0&&C[u][v]>EPS){lev[v]=lev[u]+1;q[e++]=v;}}return lev[t]>=0;}
static double dfs(int u,int t,double f){if(u==t)return f;for(int&v=itx[u];v<n;v++)if(lev[v]==lev[u]+1&&C[u][v]>EPS){double d=dfs(v,t,min(f,C[u][v]));if(d>EPS){C[u][v]-=d;C[v][u]+=d;return d;}}return 0;}
extern "C" {
// W: nn x nn symmetric; term: nt terminal ids; region masks regs[r] over terminals; out val[r], side[r*nn] (1 = region side, minimal cut)
void cuts(int nn,const double*W,int nt,const int*term,int nr,const int*regs,double*val,signed char*side){
 for(int r=0;r<nr;r++){ n=nn+2; int s=nn,t=nn+1; for(int i=0;i<n;i++)for(int j=0;j<n;j++)C[i][j]=(i<nn&&j<nn)?W[i*nn+j]:0;
  for(int k=0;k<nt;k++){ if(regs[r]>>k&1)C[s][term[k]]=1e9; else C[term[k]][t]=1e9; }
  double F=0; while(bfs(s,t)){memset(itx,0,sizeof(itx));double d;while((d=dfs(s,t,1e18))>EPS)F+=d;}
  val[r]=F; for(int i=0;i<nn;i++)side[r*nn+i]=lev[i]>=0; } }
}
