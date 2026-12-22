"""(1) Tables of moves H0, H1, H2: change of every state of (u,u',v,v'), new vertex h minimised, A=1, B=0. (2) bellx.reweight depends on which min cut it fixes."""
import sys,itertools; sys.path[:0]=['.','lane3']
def val(edges,z,new=()):                               # sum of d*[ends differ], minimised over new vertices
    best=None
    for h in itertools.product((0,1),repeat=len(new)):
        s=dict(z); s.update(zip(new,h)); c=sum(d*(s[a]!=s[b]) for a,b,d in edges); best=c if best is None else min(best,c)
    return best
def table(name,down,up,new,gain,bad):
    ok=True
    for u,q,v,r in itertools.product((0,1),repeat=4):
        z=dict(A=1,B=0,u=u,q=q,v=v,r=r); ch=val(up,z,new)-val(down,z); ok&=(ch==-gain) or bad(u,q,v,r)
    print(name,'loses exactly',gain,'in every state that is not excluded:',ok)
back=lambda E: (lambda u,q,v,r: sum(dict(u=u,q=q)[a]==0 and dict(v=v,r=r)[b]==1 for a,b in E))
E1=[('u','v'),('u','r'),('q','v'),('q','r')]; E2=[('q','v'),('u','v'),('u','r')]
table('H0',[('A','u',1),('v','B',1)],[('u','v',1)],(),1,lambda u,q,v,r: u==1 and v==0)
table('H1',[(a,b,1) for a,b in E1]+[('A','u',1),('A','q',1),('v','B',1),('r','B',1)],[(x,'h',1) for x in 'uqvr'],('h',),2,lambda *z: back(E1)(*z)>=2)
table('H2',[(a,b,1) for a,b in E2]+[('A','u',1),('v','B',1)],[(x,'h',1) for x in 'uqvr'],('h',),1,lambda u,q,v,r: back(E2)(u,q,v,r)>=2 or (q,v,u,r)==(0,0,1,1))
