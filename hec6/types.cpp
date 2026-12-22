// Vertex types for a ray R: intersecting up-sets x on subsets of {0..5} (x_J=1 iff vertex lies in the inclusion-minimal
// min cut of J) with x_{J|K} = x_J or x_K whenever R_J+R_K = R_{J|K}+R_{J&K}. Reads R indexed by mask 1..63 on stdin.
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
using namespace std; typedef uint64_t u64;
int R[64]; vector<int> ord; u64 cnt_all=0; vector<u64> out; vector<array<int,3>> con; vector<vector<array<int,3>>> at;
void rec(int i,u64 x){
  if(i==(int)ord.size()){cnt_all++;out.push_back(x);return;}
  int J=ord[i]; bool f=false; for(int b=0;b<6;b++) if(J>>b&1){int s=J&~(1<<b); if(s&&(x>>s&1)){f=true;break;}}
  bool comp = (63&~J) && (x>>(63&~J)&1);
  for(int v=0;v<2;v++){ if(!v&&f)continue; if(v&&comp)continue; u64 y=v?x|(1ULL<<J):x; bool ok=true;
    for(auto&c:at[i]){ bool a=y>>c[0]&1,b=y>>c[1]&1,d=y>>c[2]&1; if(d!=(a||b)){ok=false;break;} }
    if(ok)rec(i+1,y);} }
int main(int argc,char**argv){ R[0]=0; for(int m=1;m<64;m++) if(scanf("%d",R+m)!=1) return 1; bool use=argc>1;
  for(int m=1;m<64;m++)ord.push_back(m); stable_sort(ord.begin(),ord.end(),[](int a,int b){return __builtin_popcount(a)<__builtin_popcount(b);});
  vector<int> pos(64); for(int i=0;i<63;i++)pos[ord[i]]=i; at.resize(63); int nc=0;
  if(use) for(int J=1;J<64;J++)for(int K=J+1;K<64;K++){ if((J&K)==J||(J&K)==K)continue; if(R[J]+R[K]==R[J|K]+R[J&K]){nc++; int p=max(pos[J],max(pos[K],pos[J|K])); at[p].push_back({J,K,J|K});} }
  rec(0,0); fprintf(stderr,"or-constraints %d types %llu\n",nc,(unsigned long long)cnt_all);
  if(use) for(u64 x:out) printf("%llu\n",(unsigned long long)x); }
