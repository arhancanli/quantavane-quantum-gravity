"""The own-vertex LP fixes one min cut per region; its verdict can depend on that choice."""
import sys; sys.path[:0]=['.','lane3']
from pats import graph; from ownex import solve
D=[(i,j,1) for i in range(2) for j in range(3)]
for a,b,wu,wv in [((3,3),(2,2,2),(1,1),(1,1,1)),((3,3),(2,2,2),(2,2),(1,2,2)),((2,3),(2,2,2),(2,2),(2,2,2)),((3,3),(1,2,2),(2,2),(2,2,2))]:
    n,W,lab=graph(2,3,D,a,b,wu,wv,[{0:1},{1:1}],[{2:1},{3:1},{4:1}],5); r=[solve(6,n,W,pick=p)[0] for p in range(6)]; print('K23',a,b,wu,wv,'verdict by choice of min cuts:',r,flush=True)
