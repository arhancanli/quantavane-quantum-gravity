#include <cstdio>
#include <vector>
#include <set>
typedef unsigned u;int main(){for(int t=1;t<=5;t++){int N=1<<t;std::vector<std::vector<u>>M(t+1);M[0]={0,1};for(int k=1;k<=t;k++){int h=1<<(k-1);for(u a:M[k-1])for(u b:M[k-1])if((a&~b)==0)M[k].push_back(a|(b<<h));}
 std::set<u>S(M[t].begin(),M[t].end());long long c=0,sd=0;u full=N==32?~0u:(1u<<N)-1;for(u f:M[t]){for(int X=0;X<N;X++)if(!(f>>X&1)&&S.count(f|1u<<X))c++;u d=0;for(int X=0;X<N;X++)if(!(f>>(N-1-X)&1))d|=1u<<X;sd+=(d&full)==f;}printf("t=%d monotone %zu covers %lld selfdual %lld\n",t,M[t].size(),c,sd);}}
