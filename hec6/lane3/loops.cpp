// Balanced unit wedges with two loops. Node x: inner degree d, field d-1 to A (side 0) or B (side 1), one unit leg to a private hub joined to the terminals J(x).
// Energy up to a constant: 2*#(u=0,v=1 edges) + node costs. Counts inner edges that are NOT blocked by any tight cut (0 = no Bell path removable).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#include <random>
#include <chrono>
#include <set>
#include <string>
using namespace std; typedef unsigned u32; typedef signed char i8;
struct W{int n,m; vector<int> side; vector<pair<int,int>> E; vector<i8> df; vector<u32> rv;
 void fin(){n=side.size();m=E.size();df.assign(1<<n,0);rv.assign(1<<n,0);for(auto&e:E)if(side[e.first])swap(e.first,e.second);for(int z=0;z<1<<n;z++)for(int i=0;i<m;i++)if(!(z>>E[i].first&1)&&(z>>E[i].second&1)){df[z]+=2;rv[z]|=1u<<i;}}};
void path(W&w,int a,int b,int L){int p=a;for(int k=1;k<L;k++){w.side.push_back(w.side[p]^1);w.E.push_back({p,(int)w.side.size()-1});p=w.side.size()-1;}w.E.push_back({p,b});}
W theta(int a,int b,int c){W w;w.side={0,a&1};path(w,0,1,a);path(w,0,1,b);path(w,0,1,c);w.fin();return w;}
W eight(int a,int b){W w;w.side={0};path(w,0,0,a);path(w,0,0,b);w.fin();return w;}
W dumb(int a,int b,int d){W w;w.side={0,d&1};path(w,0,1,d);path(w,0,0,a);path(w,1,1,b);w.fin();return w;}
int t; vector<int> LAB; i8 cst[2][64][64][2]; // side,label,X,value
void labels(int maxeven){LAB.clear();for(int j=1;j<1<<t;j++){int s=__builtin_popcount(j);if((s&1)||maxeven)LAB.push_back(j);} 
 for(int j=0;j<1<<t;j++)for(int X=0;X<1<<t;X++){int m=__builtin_popcount(j&X),s=__builtin_popcount(j),d=min(m+1,s-m)-min(m,s+1-m); // +1: hub on 0 side, -1: on 1 side, 0 tie
  cst[0][j][X][0]=d<0?0:-1; cst[0][j][X][1]=d>0?1:0; cst[1][j][X][1]=d>0?0:-1; cst[1][j][X][0]=d<0?1:0;}}
int unb(const W&w,const int*J){u32 all=(1u<<w.m)-1,got=0; static i8 e[1<<12];
 for(int X=1;X<(1<<t)-1&&got!=all;X++){int N=1;e[0]=0;for(int x=0;x<w.n;x++){i8 a=cst[w.side[x]][J[x]][X][0],b=cst[w.side[x]][J[x]][X][1];for(int z=0;z<N;z++){e[z+N]=e[z]+b;e[z]+=a;}N*=2;}
  i8 mn=127;const i8*df=w.df.data();for(int z=0;z<N;z++){e[z]+=df[z];}for(int z=0;z<N;z++)mn=min(mn,e[z]);for(int z=0;z<N;z++)if(e[z]==mn)got|=w.rv[z];}
 return w.m-__builtin_popcount(got);}
vector<vector<int>> perms; int act(int p,int j){int r=0;for(int b=0;b<t;b++)if(j>>b&1)r|=1<<perms[p][b];return r;} vector<vector<unsigned char>> AC;
long long cnt=0,hits=0; int bestu=99; int first[12];
void rec(const W&w,int k,int*J,vector<int> st){ if(k==w.n){cnt++;int u=unb(w,J);if(u<bestu)bestu=u;if(!u){if(!hits)memcpy(first,J,sizeof(int)*w.n);hits++;}return;}
 for(int j:LAB){bool ok=true;vector<int> s2;for(int p:st){int q=AC[p][j];if(q<j){ok=false;break;}if(q==j)s2.push_back(p);}if(!ok)continue;J[k]=j;rec(w,k+1,J,s2);}}
int main(int c,char**v){t=atoi(v[1]);string mode=v[2];double secs=atof(v[3]);int even=atoi(v[4]);labels(even);vector<int>id(t);for(int i=0;i<t;i++)id[i]=i;do perms.push_back(id);while(next_permutation(id.begin(),id.end()));
 AC.assign(perms.size(),vector<unsigned char>(1<<t));for(size_t p=0;p<perms.size();p++)for(int j=0;j<1<<t;j++)AC[p][j]=act(p,j);
 vector<pair<string,W>> T={{"theta222",theta(2,2,2)},{"theta133",theta(1,3,3)},{"theta224",theta(2,2,4)},{"eight44",eight(4,4)},{"dumb441",dumb(4,4,1)},{"theta135",theta(1,3,5)},{"theta333",theta(3,3,3)},{"theta244",theta(2,4,4)}};
 for(int a=5;a<c;a++)for(auto&q:T)if(q.first==v[a]){W&w=q.second;int J[12];auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  if(mode=="all"){cnt=hits=0;bestu=99;vector<int>st(perms.size());for(size_t i=0;i<st.size();i++)st[i]=i;rec(w,0,J,st);printf("RESULT all t=%d %s nodes %d edges %d labels %zu orbits %lld fully-blocked %lld fewest-unblocked %d first",t,v[a],w.n,w.m,LAB.size(),cnt,hits,bestu);if(hits)for(int i=0;i<w.n;i++)printf(" %d",first[i]);printf(" sec %.1f\n",el());}
  else{mt19937 g(7);set<vector<int>>H;long long tr=0,starts=0;int bst=99;while(el()<secs){starts++;for(int i=0;i<w.n;i++)J[i]=LAB[g()%LAB.size()];int s=unb(w,J),stale=0;while(stale<600&&s&&el()<secs){int K[12];memcpy(K,J,sizeof K);K[g()%w.n]=LAB[g()%LAB.size()];if(g()%3==0)K[g()%w.n]=LAB[g()%LAB.size()];int q=unb(w,K);tr++;stale++;if(q<s||(q==s)||(g()%1000)<(q==s+1?50:3)){if(q<s)stale=0;memcpy(J,K,sizeof K);s=q;}bst=min(bst,s);}if(!s)H.insert(vector<int>(J,J+w.n));}
   if(getenv("DUMP")){int k=0;for(auto&h:H){if(k++>=atoi(getenv("DUMP")))break;printf("HIT %d %s",t,v[a]);for(int x:h)printf(" %d",x);puts("");}}printf("RESULT climb t=%d %s nodes %d edges %d labels %zu starts %lld tried %lld distinct-hits %zu fewest-unblocked %d ex",t,v[a],w.n,w.m,LAB.size(),starts,tr,H.size(),bst);if(H.size())for(int x:*H.begin())printf(" %d",x);printf("\n");}
  fflush(stdout);}
 puts("DONE");}
