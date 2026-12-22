# Sanity checks for NOTES.md (light cones, touching regions). One process, small.
import numpy as np, scipy.sparse as ss, scipy.sparse.linalg as sl, time
t0=time.time()
from mpmath import mp, mpf, cos, sin, exp, tan
mp.dps=70; H=mpf(10)**-12
def D(F,x,k):                                   # 4th order central difference, error about 1e-46
    def at(m):
        y=list(x); y[k]+=m*H; return F(y)
    A,B,P,Q=at(1),at(-1),at(2),at(-2)
    return (8*(A-B)-(P-Q))/(12*H)
def gamma(g,x):
    n=len(x); gi=g(x)**-1; dg=[D(g,x,k) for k in range(n)]
    return [mp.matrix(n,n)+mp.matrix([[sum(gi[l,s]*(dg[k][s,m]+dg[m][s,k]-dg[s][m,k]) for s in range(n))/2 for k in range(n)] for m in range(n)]) for l in range(n)]
def E_(g,x,m,k,d):                              # R_mk + d g_mk
    n=len(x); G=gamma(g,x)
    pack=lambda y:(lambda GG: mp.matrix([[GG[l][a,b] for a in range(n) for b in range(n)] for l in range(n)]))(gamma(g,y))
    dG=[D(pack,x,p) for p in range(n)]; ix=lambda a,b:a*n+b
    return sum(dG[l][l,ix(m,k)]-dG[k][l,ix(l,m)]+sum(G[l][l,s]*G[s][m,k]-G[l][k,s]*G[s][l,m] for s in range(n)) for l in range(n))+d*g(x)[m,k]
def lin(g0,dg,x,m,k,d):
    e=mpf(10)**-10; f=lambda s:E_(lambda y:g0(y)+s*e*dg(y),x,m,k,d)
    return (8*(f(1)-f(-1))-(f(2)-f(-2)))/(12*e)
# (1) d=2, perturbation (44) taken literally (only theta theta, for all v)
g2=lambda y: mp.matrix([[0,-1,0],[-1,-y[0]**2,0],[0,0,1]])/cos(y[2])**2
h=lambda y: exp(-y[0]**2/3+y[1]/5)*cos(y[2])**2*(1+y[0]*y[2]+y[1]*y[2]**2)
def dg2(y):
    M=mp.matrix(3,3); M[2,2]=2*h(y)/cos(y[2])**2; return M
x=[mpf('0.3'),mpf('0.2'),mpf('0.7')]
huu=D(lambda y:D(h,y,0),x,0); hu=D(h,x,0)
print('(1) d=2 literal (44): E_uu/(-h_uu) = %s, E_uth/(h_u tan th) = %s'%(mp.nstr(lin(g2,dg2,x,0,0,2)/(-huu),15),mp.nstr(lin(g2,dg2,x,0,2,2)/(hu*tan(x[2])),15)))
# (2) d=3, generic perturbation with dg_uu=dg_uA=0 on v=0 only
g3=lambda y: mp.matrix([[0,-1,0,0],[-1,-y[0]**2,0,0],[0,0,1,0],[0,0,0,sin(y[2])**2]])/cos(y[2])**2
def fn(i,y): return exp(mpf(i)/7*y[0]-y[0]**2/(3+i))*(1+mpf(i)/5*y[1]*y[2])*cos(y[2]*i/3+y[3])*(2+sin(y[0]*y[3]*i))
def dg3(y):
    M=mp.matrix(4,4); n=0
    for i in range(4):
        for j in range(i,4):
            n+=1; f=fn(n,y)*((y[1]) if (i==0 and j!=1) else 1); M[i,j]=M[j,i]=f
    return M
hp=lambda y:(lambda M:cos(y[2])**2*(M[2,2]+M[3,3]/sin(y[2])**2)/2)(dg3(y))
x=[mpf('0.3'),mpf(0),mpf('0.7'),mpf('0.4')]
print("(2) d=3 gauge fixed on v=0, kappa != 0: E_uu/(-h'_uu) = %s"%mp.nstr(lin(g3,dg3,x,0,0,3)/(-D(lambda y:D(hp,y,0),x,0)),15))
# (3) gauge vector on v=0 with dg_uu=c^(d-2) k(u,th), K=int_0^u k, I=int_0^u K; h' = trace of L_xi g
k0=lambda u,t:(1+u*sin(t))*(2+t)          # polynomial in u
K=lambda u,t:(u+u**2/2*sin(t))*(2+t); I=lambda u,t:(u**2/2+u**3/6*sin(t))*(2+t)
for d in (3,4,5):
    # xi_u=-c^(d-2)K/2, d_u xi_th=-d_th xi_u+2 tan(th) xi_u, integrated in u
    xi=lambda y:(lambda t:D(lambda z:cos(z[1])**(d-2)*I(z[0],z[1])/2,[y[0],t],1)-tan(t)*cos(t)**(d-2)*I(y[0],t))(y[1])
    hpr=lambda y:cos(y[1])**2*(D(xi,y,1)+(d-2)*cos(y[1])/sin(y[1])*xi(y)+(d-3)*tan(y[1])*xi(y))
    r=[]
    for ce in ('1e-3','1e-5'):
        y=[mpf('0.6'),mp.pi/2-mpf(ce)]; cc=cos(y[1]); r+= [mp.nstr(xi(y)/cc**(d-3)/(-mpf(d)/2*I(y[0],mp.pi/2)),8), mp.nstr(hpr(y)/cc**(d-1),6)]
    print('(3) d=%d: xi_th/c^(d-3) over -(d/2)I, and h\'/c^(d-1), at c=1e-3 and 1e-5:'%d,r)
print('identities %.0fs'%(time.time()-t0),flush=True)
# (4) d=3, null plane chart, step data (edge between a region and none): minimal graph vs linear limit
def run(N,tau,b=1.0,L=3.0):
    h_=L/N; ny,nz=2*N+1,N+1; y=(np.arange(ny)-N)*h_; z=h_+np.arange(nz)*h_; Y,Z=np.meshgrid(y,z,indexing='ij')
    lin=lambda Y,Z: b*(0.5+(np.arctan(Y/Z)+Y*Z/(Y**2+Z**2))/np.pi)
    f=tau*lin(Y,Z); f[:,0]=tau*b*np.where(y>1e-12,1.0,np.where(y<-1e-12,0.0,0.5))
    idx=-np.ones((ny,nz),int); inn=np.zeros((ny,nz),bool); inn[1:-1,1:-1]=True; idx[inn]=np.arange(inn.sum())
    zc=0.5*(Z[:-1,:-1]+Z[1:,1:]); yc=0.5*(Y[:-1,:-1]+Y[1:,1:])
    g=lambda f:(((f[1:,:-1]-f[:-1,:-1])+(f[1:,1:]-f[:-1,1:]))/(2*h_),((f[:-1,1:]-f[:-1,:-1])+(f[1:,1:]-f[1:,:-1]))/(2*h_))
    def solve(f,nl,it):
        for _ in range(it):
            fy,fz=g(f); q=((f[1:,1:]-f[1:,:-1]-f[:-1,1:]+f[:-1,:-1])/h_)**2/12
            w=1/(zc**2*np.sqrt(1+nl*(fy**2+fz**2+q)))    # Picard: weighted Laplace, Q1 elements
            c4=[idx[:-1,:-1],idx[1:,:-1],idx[1:,1:],idx[:-1,1:]]; f4=[f[:-1,:-1],f[1:,:-1],f[1:,1:],f[:-1,1:]]
            Ke=np.array([[4,-1,-2,-1],[-1,4,-1,-2],[-2,-1,4,-1],[-1,-2,-1,4]])/6.0
            R=[];C=[];V=[];rhs=np.zeros(inn.sum())
            for i in range(4):
                for j in range(4):
                    m=(c4[i]>=0)&(c4[j]>=0); R.append(c4[i][m]);C.append(c4[j][m]);V.append((w*Ke[i,j])[m])
                    m2=(c4[i]>=0)&(c4[j]<0); np.add.at(rhs,c4[i][m2],-(w*Ke[i,j]*f4[j])[m2])
            A=ss.csc_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(rhs.size,)*2)
            new=f.copy(); new[inn]=sl.spsolve(A,rhs); done=np.abs(new-f).max()<1e-11; f=new
            if done: break
        return f
    f=solve(f,1.0,60); u0=solve(tau*lin(Y,Z)*0+np.where(inn,0,f),0.0,2)
    def H(f,nl):
        fy,fz=g(f); q=((f[1:,1:]-f[1:,:-1]-f[:-1,1:]+f[:-1,:-1])/h_)**2/12; p2=fy**2+fz**2+q; uu=0.25*(f[1:,1:]+f[1:,:-1]+f[:-1,1:]+f[:-1,:-1])/tau
        T=np.exp(-yc**2-zc**2)*(1+uu+uu**2)
        return 0.5*(zc*T*p2/tau**2/np.sqrt(1+nl*p2)).sum()*h_**2, ((np.sqrt(1+p2)-1)/zc**2).sum()*h_**2
    a,ex=H(f,1.0); bb,_=H(u0,0.0); return a,bb,ex,h_,np.abs(f/tau-lin(Y,Z))[:, N//3:].max()
print('d=3 edge: tau, first variation (nonlinear), linear limit, ratio diff/tau, excess/(tau^2/delta^2), sup|f/tau-u| for z>1')
for N,tau in((120,.8),(120,.4),(120,.2),(120,.1),(120,.05),(120,.025)):
    a,bb,ex,h_,sup=run(N,tau); print('%.3f %.6f %.6f %.4f %.4f %.1e'%(tau,a,bb,(a-bb)/tau,ex/(tau**2/h_**2),sup),flush=True)
print('total %.0fs'%(time.time()-t0))
