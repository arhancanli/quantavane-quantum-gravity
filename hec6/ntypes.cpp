// Vertex types for any N<=7: argv N, limit; stdin R[mask], mask=1..2^N-1. See types.cpp for the definition.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
#include <algorithm>
using namespace std; typedef unsigned __int128 B;
int N,F; long lim; vector<long> R; vector<int> ord; vector<B> out; vector<vector<array<int,3>>> at; bool over=false;
void rec(int i,B x){ if(over)return; if(i==(int)ord.size()){out.push_back(x); if((long)out.size()>lim)over=true; return;}
  int J=ord[i]; bool f=false; for(int b=0;b<N;b++) if(J>>b&1){int s=J&~(1<<b); if(s&&(x>>s&1)){f=true;break;}}
  bool comp=(F&~J)&&(x>>(F&~J)&1);
  for(int v=0;v<2;v++){ if(!v&&f)continue; if(v&&comp)continue; B y=v?x|((B)1<<J):x; bool ok=true;
    for(auto&c:at[i]) if((bool)(y>>c[2]&1)!=((y>>c[0]&1)||(y>>c[1]&1))){ok=false;break;}
    if(ok)rec(i+1,y);} }
int main(int c,char**a){ N=atoi(a[1]); lim=atol(a[2]); F=(1<<N)-1; R.assign(1<<N,0); for(int m=1;m<=F;m++) if(scanf("%ld",&R[m])!=1)return 1;
  for(int m=1;m<=F;m++)ord.push_back(m); stable_sort(ord.begin(),ord.end(),[](int p,int q){return __builtin_popcount(p)<__builtin_popcount(q);});
  vector<int> pos(F+1); for(int i=0;i<F;i++)pos[ord[i]]=i; at.resize(F); long nc=0;
  for(int J=1;J<=F;J++)for(int K=J+1;K<=F;K++){ if((J&K)==J||(J&K)==K)continue; long d=R[J]+R[K]-R[J|K]-R[J&K]; if(d<0){fprintf(stderr,"SSA violated\n");return 2;} if(!d){nc++; at[max(pos[J],max(pos[K],pos[J|K]))].push_back({J,K,J|K});} }
  rec(0,0); fprintf(stderr,"%ld %s%zu\n",nc,over?">":"",out.size()); if(over)return 3;
  for(B x:out) printf("%llx%016llx\n",(unsigned long long)(x>>64),(unsigned long long)x); }
