#pragma once
// lpsrv.cpp: pool = bipartite graphs G on U x V that are a union of single edges and at most HUBS bicliques K_{P,Q} (one hidden vertex each) satisfying the ownership rule:
// the edges of the network (single edges, legs u-h, h-v) can be given to distinct slots of their end points: 1 slot per inner vertex, min(|P|,|Q|) slots per hidden vertex.
// Then n-|W|+2nu(G[W]) is realised with S(AB)=n (QG1_LANE6.md, Theorem R). Server: reads "ext k p1..pk" (side patterns), answers whether nu_I on them is a convex combination of nu_G (exact re-check).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <vector>
#include <string>
#include <sstream>
#include <iostream>
#include <algorithm>
#include <numeric>
#include <array>
using namespace std; int nu,nv,n,Q; vector<uint8_t> mark; 
static void nutab(uint32_t F, uint8_t*r){ int A=1<<nu,B=1<<nv; for(int b=0;b<B;b++)r[b]=0; for(int a=1;a<A;a++){int u=__builtin_ctz(a),a2=a&(a-1),N=(F>>(u*nv))&(B-1); for(int b=0;b<B;b++){int m=r[a2*B+b]; for(int c=N&b;c;c&=c-1){int v=__builtin_ctz(c); m=max(m,1+r[a2*B+(b&~(1<<v))]);} r[a*B+b]=m;}} }
struct Own{ int N; int cap[16]; vector<pair<int,int>> e; vector<int> in[16]; 
 bool put(int j,int s,int&vis){ if(vis>>s&1)return 0; vis|=1<<s; if((int)in[s].size()<cap[s]){in[s].push_back(j);return 1;} for(size_t i=0;i<in[s].size();i++){int q=in[s][i]; int o=e[q].first==s?e[q].second:e[q].first; if(put(q,o,vis)){in[s][i]=j;return 1;}} return 0; }
 bool add(int a,int b){ e.push_back({a,b}); int vis=0,k=e.size()-1; if(put(k,a,vis)||put(k,b,vis))return 1; e.pop_back(); return 0; } };
static void rec(const Own&w,uint32_t G,int from){ mark[G>>3]|=1<<(G&7); for(int k=from;k<nu*nv;k++) if(!(G>>k&1)){ Own x=w; if(x.add(k/nv,nu+k%nv)) rec(x,G|1u<<k,k+1);} }
static void hubs(const Own&w,uint32_t G,int left,int fromP,int fromQ){ rec(w,G,0); if(!left)return; for(int P=fromP;P<(1<<nu);P++)if(__builtin_popcount(P)>1)for(int R=(P==fromP?fromQ:0);R<(1<<nv);R++)if(__builtin_popcount(R)>1){ uint32_t K=0; for(int u=0;u<nu;u++)if(P>>u&1)K|=(uint32_t)R<<(u*nv); if((G|K)==G)continue;
   Own x=w; int h=x.N++; x.cap[h]=min(__builtin_popcount(P),__builtin_popcount(R)); bool ok=1; for(int u=0;u<nu&&ok;u++)if(P>>u&1)ok=x.add(u,h); for(int v=0;v<nv&&ok;v++)if(R>>v&1)ok=x.add(nu+v,h); if(ok)hubs(x,G|K,left-1,P,R+1);} }
static uint32_t I0;
static void setup(int c,char**v){ nu=atoi(v[1]);nv=atoi(v[2]);n=nu+nv;Q=1<<n; {stringstream s(v[3]);int a,b;while(s>>a>>b)I0|=1u<<(a*nv+b);} mark.assign((1u<<(nu*nv))/8+1,0); Own w; w.N=n; for(int i=0;i<16;i++)w.cap[i]=1; hubs(w,0,atoi(v[4]),0,0); }
