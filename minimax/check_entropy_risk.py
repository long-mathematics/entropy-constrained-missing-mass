"""Checks for entropy-risk.tex. Run with Python 3 and mpmath 1.3 or later.
The numerical checks concern the scalar approximation, not minimax risk data.
"""
from fractions import Fraction as F
from math import factorial
from itertools import product
import mpmath as mp

mp.mp.dps = 90


def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for seq in compositions(n-i, k-1):
                yield (i,) + seq


def risk(p,n):
    value = F(0)
    for y in compositions(n,len(p)):
        pr = F(factorial(n))
        for a,k in zip(p,y):
            pr *= a**k/factorial(k)
        err = F(y.count(1),n)-sum(a for a,k in zip(p,y) if k==0)
        value += pr*err**2
    return n*value


def identity(p,n):
    return (sum(a*((1-a)**(n-1)+n*a*(1-a)**n) for a in p)
            +sum(a*b*(n*(a+b)**2-1)*(1-a-b)**(n-2)
                 for i,a in enumerate(p) for j,b in enumerate(p) if i!=j))


def exact_checks():
    cnt = 0
    for weights in [(1,), (1,1), (7,2,1), (2,1,2,8), (0,2,5,11)]:
        p = [F(i,sum(weights)) for i in weights]
        for n in range(2,11):
            assert risk(p,n)==identity(p,n)
            cnt+=1
    print(cnt,'exact multinomial risk checks')
    cnt = 0
    for n in range(2,10):
        for intensities in [(1,4,3),(2,7,2,1)]:
            z,*x = [F(i,5) for i in intensities]
            T = sum(x)+z
            b = F(2,7)
            for y in compositions(n,len(x)+1):
                y0,*k = y
                miss = sum(a for a,j in zip([z]+x,y) if j==0)/T
                D = sum((j==1)-a*(j==0)-b*(j-a) for a,j in zip(x,k))
                assert y.count(1)-n*miss==D+b*(z-y0)+(T-n)*(miss-b)+(y0==1)-z*(y0==0)
                # Cancel the common exponential in the gamma-Poisson density.
                left = z**y0/factorial(y0)
                right = T**n/factorial(n)
                mult = F(factorial(n))
                for a,j in zip([z]+x,y):
                    mult *= (a/T)**j/factorial(j)
                for a,j in zip(x,k):
                    left *= a**j/factorial(j)
                assert left==right*mult
                cnt+=1
    print(cnt,'exact gamma-Poisson factorization and error decompositions')


def interpolation():
    cnt = 0
    for d,x in product((3,7,12,18),map(mp.mpf,('0.001','0.2','0.85','1'))):
        b = mp.mpf('0.4')
        z = [x*(1+mp.mpf(j)/d) for j in range(d+1)]
        q = mp.matrix([mp.mpf('0.99')]+[mp.mpf('0.01')/d]*d)
        def D(a,k):
            return (k==1)-a*(k==0)-b*(k-a)
        mat = mp.matrix([[mp.exp(-a)*(a/x)**k for a in z] for k in range(d+1)])
        rhs = mp.matrix([sum(q[j]*mat[k,j]*D(a,k) for j,a in enumerate(z)) for k in range(d+1)])
        v = mp.lu_solve(mat,rhs)
        sig = sum(v)
        vp = v-sig*q
        assert abs(sum(vp)) < mp.mpf('1e-55')
        for k in range(d+1):
            row = [mp.exp(-a)*a**k for a in z]
            res = sum((vp[j]-q[j]*D(a,k))*row[j] for j,a in enumerate(z))
            assert abs(res/sum(row[j]*q[j] for j in range(d+1))+sig) < mp.mpf('1e-50')
            cnt+=1
    print(cnt,'high-precision projected score checks')


def g(u):
    return -(1-u)*mp.log1p(-u)


def opt(L,h):
    # Solve the interior stationary equations for the three regimes tested here.
    if h < L**mp.mpf('0.75'):
        c=h/mp.sqrt(L)
        x0=(c+mp.sqrt(1+c*c))/mp.sqrt(L)
    else:
        x0=mp.lambertw(2*h/L)
    def eq(u,x):
        t=2*u*mp.exp(-x)
        return (u*(L-mp.log(x))+g(u)-h,
                1+x-t-x*(x-t)*(L-mp.log(x)+1+mp.log1p(-u)))
    u,x=mp.findroot(eq,(h/L,x0))
    assert 0<u<1 and 1/(2*L)<x<1 and max(map(abs,eq(u,x)))<mp.mpf('1e-55')
    return u*((1+x)*mp.exp(-x)-u*mp.exp(-2*x))


def expansions():
    h=mp.mpf('2')
    alpha=mp.mpf('0.5')
    beta=mp.mpf('0.3')
    xi=mp.lambertw(2*alpha)
    c=mp.mpf('1.4')
    z=c+mp.sqrt(1+c**2)
    print('Absolute errors for the scalar formula, not finite-sample simulations')
    print('log10(L)  fixed scaled correction   crossover constant   interior scaled correction')
    for power in (3,6,9,12,15):
        L=mp.mpf(10)**power
        fixed=(h/opt(L,h)-L-mp.log(L)/2-mp.mpf('1.5')-h)*mp.sqrt(L)
        cross=c*mp.sqrt(L)/opt(L,c*mp.sqrt(L))-L-c*mp.sqrt(L)-mp.log(L)/2
        inside=L*(opt(L,alpha*L+beta)-xi/2-xi**2/4)
        errs=[abs(fixed+2*h+mp.mpf(1)/3),abs(cross-(1-mp.log(z)+z*z/2-2*c*z+c*c)),
              abs(inside-mp.exp(-xi)*(beta+alpha*mp.log(xi)-g(alpha)))]
        print(f'{power:8d}',*(f'{float(e):22.8g}' for e in errs))
    assert max(errs)<mp.mpf('0.0001')
    for a in map(mp.mpf,('0.1','0.25','0.5','0.75','1')):
        w=mp.lambertw(2*a)
        print('alpha =',mp.nstr(a,4),'  constant =',mp.nstr(w/2+w*w/4,16))


if __name__=='__main__':
    exact_checks()
    interpolation()
    expansions()
