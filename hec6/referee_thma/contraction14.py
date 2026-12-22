"""Exact check that the Ju-Czech map (arXiv 2611.21726, eq. 14) is a contraction with the right boundary values: (14) is valid."""
import itertools
L=[(5,'ACDE'),(4,'BCDF'),(4,'BCEG'),(5,'ACFG')]; R=[(4,'B'),(2,'ADE'),(3,'ACEF'),(2,'BCDEF'),(1,'ACDG'),(2,'AFG'),(2,'BCEFG')]
rows='''0000 0000000000000000 0001 0000001100001110 1000 0000111101000000 1001 0000111110011100 0100 0000000001100011 0101 0000001111101111
1100 0000110001110000 1101 0000101111111000 0010 0000000001100011 0011 0000000000011111 1010 0000111111100011 1011 0000101110011011
0110 1111000001100011 0111 0000000001101011 1110 0000100001100011 1111 0000001111110011'''.split()
f=dict(zip(rows[::2],rows[1::2])); Rb=[r for c,r in R for _ in range(c)]; assert len(f)==16
bad=sum(sum(a!=b for a,b in zip(f[x],f[y]))>sum(c for (c,_),a,b in zip(L,x,y) if a!=b) for x,y in itertools.combinations(f,2))
bd=all(f[''.join('01'[p in r] for _,r in L)]==''.join('01'[p in r] for r in Rb) for p in 'ABCDEFGO')
print('RESULT pairs 120, contraction violations',bad,'; all 8 boundary conditions',bd)
