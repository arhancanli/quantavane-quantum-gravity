# Independent small checks for the light-cone snippet (numpy only). No code of the author used.
import numpy as np, math, time
t0 = time.time()
rng = np.random.default_rng(7)

# ---------- 1. slice: hyperboloid and induced metric (d=3), random points ----------
bad = 0.0
for _ in range(200):
    tau = 10**rng.uniform(-2, 1); s = -rng.uniform(.05, 3); th = rng.uniform(0, 1.5)
    u = math.sinh(s)/tau; v = -tau*math.tanh(s/2)
    z = -math.cos(th)/u; t = -1/u+v; x = -math.sin(th)/u
    bad = max(bad, abs((t*t-x*x-z*z)/tau**2-1))
    us = math.cosh(s)/tau; vs = -tau/2/math.cosh(s/2)**2
    bad = max(bad, abs(-2*us*vs-u*u*vs*vs-1))
print("1. hyperboloid + induced metric, max error %.1e" % bad)

# ---------- 2. linearised Einstein tensor E_uu = -h_uu at v=0 (generic k), by finite differences ----------
# coordinates (u,v,theta[,phi]); full nonlinear Ricci by central differences for g0+eps*dg', odd part in eps
def make(d, gauge=True):
    n = d+1
    a = rng.uniform(-1, 1, size=(n, n, 6)); a = (a+a.transpose(1, 0, 2))/2
    def k(X, m, l):
        c = a[m, l]; u, v, th = X[0], X[1], X[2]; ph = X[3] if d == 3 else 0.
        return c[0]+c[1]*math.sin(u+.3)+c[2]*v*math.cos(u)+c[3]*th*u*u+c[4]*math.sin(ph+u)*math.sin(th)**2+c[5]*u*math.cos(th)
    def g(X, eps):
        u, v, th = X[0], X[1], X[2]; c = math.cos(th); G = np.zeros((n, n))
        G[0, 1] = G[1, 0] = -1/c**2; G[1, 1] = -u*u/c**2; G[2, 2] = 1/c**2
        if d == 3: G[3, 3] = math.sin(th)**2/c**2
        for m in range(n):
            for l in range(n):
                w = k(X, m, l)*c**(d-2)
                if gauge and (m == 0 or l == 0) and not (m == 1 or l == 1): w *= v   # uu, uA vanish on v=0
                G[m, l] += eps*w
        return G
    return g, k, n
def ricci(g, X, eps, H):
    n = len(X); I = np.eye(n)
    def gam(Y):
        gi = np.linalg.inv(g(Y, eps)); D = np.array([(g(Y+H*I[r], eps)-g(Y-H*I[r], eps))/(2*H) for r in range(n)])
        L = .5*(np.einsum('amb->mab', D)+np.einsum('bma->mab', D)-D)  # L[m,a,b]
        return np.einsum('lm,mab->lab', gi, L)
    G = gam(X); dG = np.array([(gam(X+H*I[r])-gam(X-H*I[r]))/(2*H) for r in range(n)])
    return np.einsum('llab->ab', dG)-np.einsum('blal->ab', dG)+np.einsum('llm,mab->ab', G, G)-np.einsum('lam,mbl->ab', G, G)
for d in (2, 3):
    g, k, n = make(d); X = np.array([.37, 0., .8, .5][:n]); e = 1e-3; H = 2e-3
    Rp, Rm = ricci(g, X, e, H), ricci(g, X, -e, H)
    E = (Rp[0, 0]+d*g(X, e)[0, 0]-Rm[0, 0]-d*g(X, -e)[0, 0])/(2*e)
    def h(u):
        Y = X.copy(); Y[0] = u; c = math.cos(Y[2]); r = k(Y, 2, 2)*c**(d-2)
        if d == 3: r += k(Y, 3, 3)*c**(d-2)/math.sin(Y[2])**2
        return .5*c*c*r
    q = 1e-3; hh = (h(.37+q)-2*h(.37)+h(.37-q))/q/q
    print("2. d=%d  E_uu=%.6f  -h_uu=%.6f   (background residual %.1e)" % (d, E, -hh, abs(ricci(g, X, 0, H)+d*g(X, 0)).max()))

# ---------- 3. identity (Hh): direct 1/2 int tr dg = int h dA - int Phi, d=2,3, U=A+B sin(theta)cos(phi) ----------
# k_uu, k_uth, k_uph, k_thth.. chosen smooth on the closed hemisphere (scalars times one-forms from x,y,chi)
def gl(a, b, n): x, w = np.polynomial.legendre.leggauss(n); return (b-a)/2*x+(a+b)/2, (b-a)/2*w
def direct_vs_h(d, A, B):
    # k = P du^2 + 2 Q du dx + R dx^2 + S dchi^2 with x = sin th cos ph, chi = cos th; polynomials in u,x,chi
    P = lambda u, x, c: 1.3*u*u-.7*u*x+.4+.5*c*u
    Q = lambda u, x, c: .8*u+.3*x*u*u-.2*c
    R = lambda u, x, c: .6*u-1.1*u*u+x
    S = lambda u, x, c: .9*u*u+.2*x+.5
    # xi_u = chi^(d-2) K, K=-1/2 int_0^u P;  solve xi_A along rays
    K = lambda u, x, c: -.5*(1.3*u**3/3-.35*u*u*x+.4*u+.25*c*u*u)
    iK = lambda u, x, c: -.5*(1.3*u**4/12-.35*u**3*x/3+.2*u*u+.25*c*u**3/3)
    iKx = lambda u, x, c: -.5*(-.35*u**3/3); iKc = lambda u, x, c: -.5*(.25*u**3/3)
    iQ = lambda u, x, c: .4*u*u+.1*x*u**3-.2*c*u
    # xi (as one-form on hemisphere) = chi^(d-2)[-iQ dx - iKx dx - iKc dchi] - d chi^(d-3) iK dchi
    ax = lambda u, x, c: -(iQ(u, x, c)+iKx(u, x, c)); ac = lambda u, x, c: -iKc(u, x, c)
    if d == 2:
        T, W = gl(-math.pi/2, math.pi/2, 200); PH = np.zeros(1); WP = np.ones(1)
    else:
        T, W = gl(0, math.pi/2, 120); PH = np.arange(64)*2*math.pi/64; WP = np.full(64, 2*math.pi/64)
    th, ph = np.meshgrid(T, PH, indexing='ij'); w = np.outer(W, WP)*(np.sin(th) if d == 3 else 1)
    x, c = np.sin(th)*np.cos(ph), np.cos(th); U = A+B*x
    gxx, gxc, gcc = 1-x*x, -x*c, 1-c*c       # round metric products of dx,dchi
    tr = B*B*P(U, x, c)*gxx+2*B*Q(U, x, c)*gxx+R(U, x, c)*gxx+S(U, x, c)*gcc
    direct = .5*np.sum(w*c**(1-d)*c**d*tr)
    # div_hyp xi at fixed u: chi^(d-1) div_round( chi^(3-d) xi^sharp ), chi^(3-d) xi = chi(ax dx+ac dchi) - d iK dchi
    def divr(u):  # div(f dx)= <df,dx> - (d-1) x f ; same for chi
        e = 1e-5
        dx = lambda F: (F(u, x+e, c)-F(u, x-e, c))/(2*e); dc = lambda F: (F(u, x, c+e)-F(u, x, c-e))/(2*e)
        F1 = lambda u, x, c: c*ax(u, x, c); F2 = lambda u, x, c: c*ac(u, x, c)-d*iK(u, x, c)
        return dx(F1)*gxx+dc(F1)*gxc-(d-1)*x*F1(u, x, c)+dx(F2)*gxc+dc(F2)*gcc-(d-1)*c*F2(u, x, c)
    h = .5*c**d*(R(U, x, c)*gxx+S(U, x, c)*gcc)+c**(d-1)*divr(U)
    inth = np.sum(w*c**(1-d)*h)
    # Phi: xi_theta = chi^(d-3) Phi, dchi = -dtheta at the boundary -> Phi = + d iK
    if d == 2: bx = np.array([-1., 1.]); bw = np.ones(2)
    else: bx = np.cos(PH); bw = WP
    Phi = np.sum(bw*d*iK(A+B*bx, bx, 0.))
    return direct, inth-Phi, Phi
for d in (2, 3):
    for A, B in ((.3, .5), (-.4, .9)):
        a, b, p = direct_vs_h(d, A, B); print("3. d=%d  direct %.9f   int h - int Phi %.9f   (Phi part %.4f)" % (d, a, b, p))

# ---------- 4. falsity of A1: d=2, null piece i, cutoff kept, tilt removed ----------
# exact regulated lengths between cutoff points z=delta: cosh L = 1 + (Du*Dv)/(2 delta^2)
L = lambda uv, de: math.acosh(1+uv/(2*de*de))
de = 1e-3; Duc = Dvc = 1.; Dui = .7
for Dvi in (1e-2, 1e-6, 1e-10, 1e-14):
    I = L(Duc*Dvc, de)+L(Dui*Dvi, de)-L((Duc+Dui)*(Dvc+Dvi), de)
    lg = math.log(Duc*Dvc*Dui*Dvi/((Duc+Dui)*(Dvc+Dvi)*de*de))
    print("4. Dv_i=%.0e  I(c:i)*4G: exact regulated length %.4f ; log formula %.4f" % (Dvi, I, lg))
print("   limit of exact: -log(1+Du_i/Du_c) = %.4f" % -math.log(1.7))

# ---------- 5. window (R2): exponents of delta ----------
for d in (2, 3, 4, 5, 10):
    a = (2*d-1)/4
    print("5. d=%d: tau/delta %+.2f, excess tau^2 delta^(1-d) %+.2f, floor F %+.2f, first order on floor %+.2f, cut tau^3 delta^-d %+.2f, F/A %+.2f"
          % (d, a-1, 2*a+1-d, a+1-d, d-2*a, 3*a-d, a-1))
print("time %.1fs" % (time.time()-t0))

# 6. MMI in d=3 with a shared edge, null-plane example: gain K>0, linear model; and A1 with adapted cutoff. numpy only
import numpy as np, math
P=lambda x,z:(np.arctan2(x,z)+x*z/(x*x+z*z))/math.pi        # step data: f_ci = 1/2 - P, f_cj = 1/2 + P
e=1e-4
for x,z in ((.3,.9),(-1.2,.4)):
    f=P; fx=(f(x+e,z)-f(x-e,z))/2/e; lap=(f(x+e,z)+f(x-e,z)+f(x,z+e)+f(x,z-e)-4*f(x,z))/e/e; fz=(f(x,z+e)-f(x,z-e))/2/e
    print("step solution: z^2 div(z^-2 grad f) = %.1e, limits %.6f %.6f"%(lap-2*fz/z,P(50.,1e-3),P(-50.,1e-3)))
# strip of width 1 in d=3: depth z* = Gamma(1/4)/(2 sqrt(pi) Gamma(3/4))
zs=math.gamma(.25)/(2*math.sqrt(math.pi)*math.gamma(.75)); print("strip depth z* = %.4f, slope of f_ci on the axis at z*: %.4f"%(zs,-2/(math.pi*zs)))
# first variation of area at crease of min(f_ci,f_cj)=1/2-|P| along x=0, z>z*: move crease down by phi: linear gain = int phi z^-2 * 2|P_x| dz >0
z=np.linspace(zs,zs+40,400001); phi=np.where(z<zs+2,np.sin(math.pi*(z-zs)/2)**2,0); g=np.sum(phi*z**-2*2*(2/(math.pi*z)))*(z[1]-z[0])
# test function phi(z)*max(0,1-|x|/w), quadratic cost 1/2 int z^-2 |grad|^2
best=0
for w in (.3,.5,.8,1.2,2.):
    dphi=np.gradient(phi,z); q=.5*np.sum(z**-2*(phi**2*2/w+dphi**2*2*w/3))*(z[1]-z[0]); best=max(best,g*g/4/q)
print("linear model: MMI gain at least %.4f (units L^2/4G), independent of the tilt"%best)
# 7. A1 with cutoff chi=delta, truncated areas, d=2, k_uu=kappa: H = (2/3) kappa B^2, B=(u_R-u_L)/2
th,w=np.polynomial.legendre.leggauss(60); th=th*math.pi/2; w=w*math.pi/2
for uL,uR,bi in ((-1.,.5,.7),(0.,0.,.7)):
    H=lambda R,L:.5*np.sum(w*np.cos(th)*(((R-L)/2*np.cos(th))**2)); print("H(c)=%.4f H(ci)=%.4f  I(c:i) -> eps*kappa/4G * %.4f"%(H(uR,uL),H(uR+bi,uL),H(uR,uL)-H(uR+bi,uL)))
