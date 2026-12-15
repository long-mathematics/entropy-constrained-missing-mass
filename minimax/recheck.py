"""Additional stress checks for the Hexagon version. Requires mpmath and sympy."""
from fractions import Fraction as F
from itertools import product
import mpmath as mp
import sympy as sy

def series_check():
    # t=L^(-1/2), ell=log L treated as a formal parameter.
    t,k,h,ell=sy.symbols("t k h ell")
    def trunc(y):
        return sy.series(y,t,0,4).removeO().expand()
    x=t+k*t*t
    u=h*t*t*(1-(1+ell/2)*t*t+k*t**3)
    cost_over_h=trunc(u/(h*t*t)*(1+t*t*(1+ell/2-sy.log(1+k*t))))
    assert cost_over_h==1
    J_scaled=trunc(u/(h*t*t)*((1+x)*sy.exp(-x)-u*sy.exp(-2*x)))
    inv=trunc(1/J_scaled)
    assert sy.simplify(inv-1-(ell/2+sy.Rational(3,2)+h)*t**2+(2*h+sy.Rational(1,3))*t**3)==0
    print("Fixed-budget inverse series through L^(-1/2) verified symbolically")

def rounding():
    cnt=0
    for n,u,x in product(range(2,26),[F(i,20) for i in range(1,21)],[F(i,15) for i in range(1,16)]):
        m=n*u//x
        if m==0:
            assert u<1/F(n)
        else:
            y=n*u/m
            assert y>=x and u*(y-x)<=2*x*x/n
        cnt+=1
    print(cnt,"exact rounding checks including u=1")

def score():
    # Construct the actual path by exponentiating the linear interpolation
    # operator and normalizing. Integrate the score at fixed rare counts.
    mp.mp.dps=52
    x=mp.mpf('0.64'); b=mp.mpf('0.35'); d=3
    grid=[x*(1+mp.mpf(j)/d) for j in range(d+1)]
    A=mp.matrix([[mp.exp(-z)*z**k for z in grid] for k in range(d+1)])
    B=mp.matrix([[A[k,j]*((k==1)-z*(k==0)-b*(k-z)) for j,z in enumerate(grid)] for k in range(d+1)])
    V=A**-1*B
    w=mp.mpf('0.002')/mp.norm(V,1)
    q0=mp.matrix(['0.97','0.01','0.01','0.01'])
    nodes,weights=mp.gauss_quadrature(40,"legendre")
    labels=[(i,j,k) for i,j,k in product(range(d+1), repeat=3) if i+j+k<=d]
    out=[0]*len(labels)
    for a,mass in zip(nodes,weights):
        q=mp.expm(w*a*V)*q0
        q=q/sum(q)
        assert min(q)>0
        dq=V*q-q*sum(V*q)
        prob=A*q
        deriv=A*dq
        dens=mp.cos(mp.pi*a/2)**2
        for i,y in enumerate(labels):
            # The truncation indicator is constant at each allowed observation.
            obs=mp.fprod(prob[k]/mp.factorial(k) for k in y)
            sc=sum(deriv[k]/prob[k] for k in y)
            out[i]+=mass*obs*(w*dens*sc-mp.pi/2*mp.sin(mp.pi*a))
    assert max(map(abs,out)) < mp.mpf('1e-43')
    print(len(out),"observed score integration checks on a nonconstant path, max absolute residual",mp.nstr(max(map(abs,out)),5))
if __name__=="__main__":
    series_check()
    rounding()
    score()
