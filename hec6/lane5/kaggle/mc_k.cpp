// min cuts for many terminal bipartitions on one sparse graph. nodes n, edges m, terminals nt (node ids tn). mask bit k: terminal k on source side.
#include <cstdint>
#include <vector>
#include <cstring>
typedef long long ll; using namespace std;
struct G{int n; vector<int> st,to,rev; vector<ll> cap,r; vector<int> lev,it,q; vector<uint8_t> S,T;
 ll dfs(int v,ll f){ if(T[v])return f; ll tot=0; for(int&i=it[v];i<st[v+1];i++){int y=to[i]; if(r[i]>0&&lev[y]==lev[v]+1){ll d=dfs(y,f-tot<r[i]?f-tot:r[i]); if(d){r[i]-=d;r[rev[i]]+=d;tot+=d;if(tot==f)return tot;}}} lev[v]=-1; return tot;} };
extern "C" void mincuts(int n,int m,const int*eu,const int*ev,const ll*w,int nt,const int*tn,int nr,const uint32_t*mask,ll*val,uint8_t*smin,uint8_t*smax){
 G g; g.n=n; g.st.assign(n+1,0); int M=0; for(int e=0;e<m;e++)if(w[e]>0){g.st[eu[e]+1]++;g.st[ev[e]+1]++;M+=2;} for(int i=0;i<n;i++)g.st[i+1]+=g.st[i];
 g.to.resize(M);g.rev.resize(M);g.cap.resize(M); vector<int> p(g.st.begin(),g.st.end()-1);
 for(int e=0;e<m;e++)if(w[e]>0){int a=p[eu[e]]++,b=p[ev[e]]++; g.to[a]=ev[e];g.to[b]=eu[e];g.rev[a]=b;g.rev[b]=a;g.cap[a]=g.cap[b]=w[e];}
 g.lev.resize(n);g.it.resize(n);g.q.resize(n);g.S.resize(n);g.T.resize(n);
 for(int k=0;k<nr;k++){ g.r=g.cap; fill(g.S.begin(),g.S.end(),0);fill(g.T.begin(),g.T.end(),0); for(int i=0;i<nt;i++)(mask[k]>>i&1?g.S:g.T)[tn[i]]=1; ll F=0;
  while(1){ fill(g.lev.begin(),g.lev.end(),-1); int h=0,t=0; bool hit=false; for(int v=0;v<n;v++)if(g.S[v]){g.lev[v]=0;g.q[t++]=v;}
   while(h<t){int v=g.q[h++]; if(g.T[v]){hit=true;continue;} for(int i=g.st[v];i<g.st[v+1];i++)if(g.r[i]>0&&g.lev[g.to[i]]<0){g.lev[g.to[i]]=g.lev[v]+1;g.q[t++]=g.to[i];}}
   if(!hit){for(int v=0;v<n;v++)smin[(size_t)k*n+v]=g.lev[v]>=0;break;}
   for(int v=0;v<n;v++)g.it[v]=g.st[v]; for(int v=0;v<n;v++)if(g.S[v])F+=g.dfs(v,(ll)1<<60);}
  val[k]=F; vector<uint8_t> b(g.T); int h=0,t=0; for(int v=0;v<n;v++)if(b[v])g.q[t++]=v;
  while(h<t){int v=g.q[h++]; for(int i=g.st[v];i<g.st[v+1];i++)if(g.r[g.rev[i]]>0&&!b[g.to[i]]){b[g.to[i]]=1;g.q[t++]=g.to[i];}}
  for(int v=0;v<n;v++)smax[(size_t)k*n+v]=!b[v]; } }
