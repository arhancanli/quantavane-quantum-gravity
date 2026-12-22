// min cuts on the 5-cube (32 vertices, 80 edges). edges ordered as Prob.E: for v, for i in 0..4 if !(v>>i&1): (v,v|1<<i)
#include <cstdint>
#include <cstring>
typedef long long ll; typedef uint32_t u32;
static int eid[32][5]; static bool init_=false;
static void ini(){int k=0;for(int v=0;v<32;v++)for(int i=0;i<5;i++)if(!(v>>i&1)){eid[v][i]=k;eid[v|1<<i][i]=k;k++;}init_=true;}
static ll r[32][5]; static int lev[32], itp[32]; static u32 T_;
static ll dfs(int v,ll f){ if(T_>>v&1) return f; ll tot=0; for(int&i=itp[v];i<5;i++){int y=v^(1<<i); if(r[v][i]>0&&lev[y]==lev[v]+1){ll d=dfs(y,f-tot<r[v][i]?f-tot:r[v][i]); if(d){r[v][i]-=d;r[y][i]+=d;tot+=d;if(tot==f)return tot;}}} lev[v]=-1; return tot;}
extern "C" void mincuts(const ll*c,int n,const u32*src,const u32*snk,ll*val,u32*smin,u32*smax){
 if(!init_)ini();
 for(int k=0;k<n;k++){ for(int v=0;v<32;v++)for(int i=0;i<5;i++)r[v][i]=c[eid[v][i]];
  T_=snk[k]; u32 S=src[k]; ll F=0; u32 seen=0;
  while(1){ memset(lev,-1,sizeof lev); seen=S; u32 fr=S; int d=0; for(int v=0;v<32;v++)if(S>>v&1)lev[v]=0;
   while(fr){u32 nx=0;d++;for(u32 q=fr;q;q&=q-1){int v=__builtin_ctz(q);for(int i=0;i<5;i++){int y=v^(1<<i);if(r[v][i]>0&&!(seen>>y&1)){seen|=1u<<y;nx|=1u<<y;lev[y]=d;}}}fr=nx;}
   if(!(seen&T_))break; memset(itp,0,sizeof itp); for(int v=0;v<32;v++)if(S>>v&1)F+=dfs(v,(ll)1<<60);}
  val[k]=F; smin[k]=seen; u32 b=T_,fr=T_; while(fr){u32 nx=0;for(u32 q=fr;q;q&=q-1){int v=__builtin_ctz(q);for(int i=0;i<5;i++){int y=v^(1<<i);if(r[y][i]>0&&!(b>>y&1)){b|=1u<<y;nx|=1u<<y;}}}fr=nx;} smax[k]=~b;}
}
