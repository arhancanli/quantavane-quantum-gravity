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
using namespace std; int nu,nv,n,Q; vector<uint8_t> mark; 
static void nutab(uint32_t F, uint8_t*r){ int A=1<<nu,B=1<<nv; for(int b=0;b<B;b++)r[b]=0; for(int a=1;a<A;a++){int u=__builtin_ctz(a),a2=a&(a-1),N=(F>>(u*nv))&(B-1); for(int b=0;b<B;b++){int m=r[a2*B+b]; for(int c=N&b;c;c&=c-1){int v=__builtin_ctz(c); m=max(m,1+r[a2*B+(b&~(1<<v))]);} r[a*B+b]=m;}} }
struct Own{ int N; int cap[16]; vector<pair<int,int>> e; vector<int> in[16]; 
 bool put(int j,int s,int&vis){ if(vis>>s&1)return 0; vis|=1<<s; if((int)in[s].size()<cap[s]){in[s].push_back(j);return 1;} for(size_t i=0;i<in[s].size();i++){int q=in[s][i]; int o=e[q].first==s?e[q].second:e[q].first; if(put(q,o,vis)){in[s][i]=j;return 1;}} return 0; }
 bool add(int a,int b){ e.push_back({a,b}); int vis=0,k=e.size()-1; if(put(k,a,vis)||put(k,b,vis))return 1; e.pop_back(); return 0; } };
static void rec(const Own&w,uint32_t G,int from){ mark[G>>3]|=1<<(G&7); for(int k=from;k<nu*nv;k++) if(!(G>>k&1)){ Own x=w; if(x.add(k/nv,nu+k%nv)) rec(x,G|1u<<k,k+1);} }
static void hubs(const Own&w,uint32_t G,int left,int fromP,int fromQ){ rec(w,G,0); if(!left)return; for(int P=fromP;P<(1<<nu);P++)if(__builtin_popcount(P)>1)for(int R=(P==fromP?fromQ:0);R<(1<<nv);R++)if(__builtin_popcount(R)>1){ uint32_t K=0; for(int u=0;u<nu;u++)if(P>>u&1)K|=(uint32_t)R<<(u*nv); if((G|K)==G)continue;
   Own x=w; int h=x.N++; x.cap[h]=min(__builtin_popcount(P),__builtin_popcount(R)); bool ok=1; for(int u=0;u<nu&&ok;u++)if(P>>u&1)ok=x.add(u,h); for(int v=0;v<nv&&ok;v++)if(R>>v&1)ok=x.add(nu+v,h); if(ok)hubs(x,G|K,left-1,P,R+1);} }
int main(int c,char**v){ nu=atoi(v[1]);nv=atoi(v[2]);n=nu+nv;Q=1<<n; uint32_t I=0; {stringstream s(v[3]);int a,b;while(s>>a>>b)I|=1u<<(a*nv+b);} int H=atoi(v[4]); double mb=atof(v[5]); mark.assign((1u<<(nu*nv))/8+1,0);
 Own w; w.N=n; for(int i=0;i<16;i++)w.cap[i]=1; hubs(w,0,H,0,0); int A=1<<nu,B=1<<nv; vector<uint8_t> tI(A*B),r(A*B); nutab(I,tI.data()); vector<uint32_t> gs; vector<int> bad; vector<int8_t> D; long tot=0; 
 for(uint32_t G=0;G<(1u<<(nu*nv));G++)if(mark[G>>3]>>(G&7)&1){ tot++; nutab(G,r.data()); int k=0; for(int i=0;i<A*B;i++)k+=r[i]!=tI[i]; if(k<=mb*Q){gs.push_back(G);bad.push_back(k);} }
 bool self=mark[I>>3]>>(I&7)&1; mark.clear(); mark.shrink_to_fit(); int M=gs.size(); vector<int> od(M); iota(od.begin(),od.end(),0); stable_sort(od.begin(),od.end(),[&](int a,int b){return bad[a]<bad[b];}); D.resize((size_t)M*Q); vector<uint32_t> g2(M); vector<int> b2(M);
 for(int j=0;j<M;j++){ g2[j]=gs[od[j]];b2[j]=bad[od[j]]; nutab(g2[j],r.data()); for(int o=0;o<Q;o++){int i=((~o)&(A-1))*B+(o>>nu); D[(size_t)j*Q+o]=(int8_t)((int)r[i]-(int)tI[i]);} }
 printf("POOL %ld kept %d smallest bad %d of %d; I itself in pool: %d\n",tot,M,M?b2[0]:-1,Q,(int)self); fflush(stdout); vector<int> tier; for(double f:{.06,.12,.25,.5,1.}){int k=upper_bound(b2.begin(),b2.end(),(int)(f*Q))-b2.begin(); if(k&&(tier.empty()||k>tier.back()))tier.push_back(k);}
 string line; typedef long double ld;
 auto solve=[&](const vector<int>&p,int lim,vector<int>&S,vector<ld>&l,vector<double>&x)->bool{ int k=p.size(); auto d=[&](int j,int i){return (double)D[(size_t)j*Q+p[i]];}; S.assign(1,0); l.assign(1,1); x.assign(k,0); for(int i=0;i<k;i++)x[i]=d(0,i);
  for(int it=0;it<3000;it++){ double xx=0; for(double y:x)xx+=y*y; if(xx<1e-14)return 1; int bj=-1; double bv=1e18; vector<float> xf(x.begin(),x.end()); for(int j=0;j<lim;j++){const int8_t*q=&D[(size_t)j*Q]; float s=0; for(int i=0;i<k;i++)s+=xf[i]*q[p[i]]; if(s<bv){bv=s;bj=j;}} if(bv>xx-1e-7*(1+xx))return 0; if(find(S.begin(),S.end(),bj)!=S.end())return xx<1e-9; S.push_back(bj); l.push_back(0);
   for(;;){ int m=S.size(); vector<vector<ld>> a(m+1,vector<ld>(m+2,0)); for(int i=0;i<m;i++){for(int j=0;j<m;j++){ld s=0;for(int y=0;y<k;y++)s+=d(S[i],y)*d(S[j],y);a[i][j]=s;}a[i][m]=1;a[m][i]=1;} a[m][m+1]=1; bool sing=0; for(int q=0;q<=m;q++){int pv=q;for(int i=q;i<=m;i++)if(fabsl(a[i][q])>fabsl(a[pv][q]))pv=i; if(fabsl(a[pv][q])<1e-12){sing=1;break;} swap(a[pv],a[q]); for(int i=0;i<=m;i++)if(i!=q){ld f=a[i][q]/a[q][q]; if(f!=0)for(int j=q;j<=m+1;j++)a[i][j]-=f*a[q][j];}} if(sing){S.pop_back();l.pop_back();return xx<1e-9;}
    vector<ld> y(m); bool pos=1; for(int i=0;i<m;i++){y[i]=a[i][m+1]/a[i][i]; if(y[i]<1e-10)pos=0;} if(pos){l=y;break;} ld th=1; for(int i=0;i<m;i++)if(y[i]<1e-10&&l[i]-y[i]>1e-15)th=min(th,l[i]/(l[i]-y[i])); vector<int>S2;vector<ld>l2; for(int i=0;i<m;i++){ld z=(1-th)*l[i]+th*y[i]; if(z>1e-10){S2.push_back(S[i]);l2.push_back(z);}} if(S2.size()==S.size()){S2.pop_back();l2.pop_back();} S=S2;l=l2; }
   for(int i=0;i<k;i++){x[i]=0;for(size_t j=0;j<S.size();j++)x[i]+=(double)l[j]*d(S[j],i);} } return 0; };
 auto exact=[&](const vector<int>&S,const vector<ld>&l,long long&L,vector<long long>&z){ L=1; for(ld y:l){ long long bp=0,bq=1; for(long long q=1;q<=4000;q++){ld t=y*q; long long r0=llroundl(t); if(fabsl(t-r0)<1e-8L*q){bp=r0;bq=q;break;}} if(!bp)return false; L=std::lcm(L,bq); if(L>2000000)return false;} z.clear(); long long s=0; for(ld y:l){z.push_back(llroundl(y*L));s+=z.back();} return s==L; };
 while(getline(cin,line)){ stringstream s(line); int ext,k; s>>ext>>k; vector<int>p(k); for(int&y:p)s>>y; vector<int>S; vector<ld>l; vector<double>x; bool ok=0; int lim=0; for(int T:tier){lim=T; if(solve(p,T,S,l,x)){ok=1;break;}} if(!ok){printf("INF"); for(double y:x)printf(" %.4f",y); printf("\n"); fflush(stdout); continue;}
  long long L=0; vector<long long> z; bool ex=exact(S,l,L,z); auto badset=[&](vector<int>&o){o.clear(); for(int q=0;q<Q;q++){long long t=0; for(size_t j=0;j<S.size();j++)t+=z[j]*D[(size_t)S[j]*Q+q]; if(t)o.push_back(q);}}; vector<int> bd; if(ex){badset(bd); for(int y:p)if(binary_search(bd.begin(),bd.end(),y))ex=0;} if(!ex){printf("ROUND\n");fflush(stdout);continue;}
  uint32_t rs=12345+k; for(int e=0;e<ext&&!bd.empty();e++){ rs=rs*1103515245u+12345; int q=bd[(rs>>8)%bd.size()]; vector<int>p2=p; p2.push_back(q);p2.push_back((Q-1)^q); vector<int>So=S;vector<ld>lo=l;auto zo=z;auto Lo=L;auto bo=bd; if(solve(p2,lim,S,l,x)&&exact(S,l,L,z)){badset(bd); bool g=1; for(int y:p2)if(binary_search(bd.begin(),bd.end(),y))g=0; if(g&&bd.size()<=bo.size()+Q/16){p=p2;continue;}} S=So;l=lo;z=zo;L=Lo;bd=bo; }
  printf("OK %lld %zu",L,S.size()); for(size_t j=0;j<S.size();j++)printf(" %u %lld",g2[S[j]],z[j]); printf(" %zu",bd.size()); for(int y:bd)printf(" %d",y); printf("\n"); fflush(stdout); } }
