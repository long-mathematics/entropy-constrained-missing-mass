"""Run with Python 3 and mpmath. Exact checks use rational arithmetic."""
from fractions import Fraction as Q
from math import factorial as fac, comb, prod
from collections import Counter
import mpmath as mp

def parts(n, top=None):
    if n == 0:
        yield ()
    else:
        for i in range(min(n, top or n), 0, -1):
            for rest in parts(n-i, i):
                yield (i,)+rest

def fall(m,k):
    return prod(range(m-k+1,m+1))

def dust(n,m,t):
    total=Q(0)
    checked=0
    for p in parts(n):
        l=p.count(1)
        k=len(p)
        mult=Q(fac(n),prod(fac(i) for i in p)*prod(fac(i) for i in Counter(p).values()))
        moment=Q(0)
        if k-l>m:
            continue
        for j in range(max(0,k-m),l+1):
            u=m-k+j
            prob=mult*comb(l,j)*fall(m,k-j)*t**j*((1-t)/m)**(n-j)
            total+=prob
            target=t+(1-t)*u/m
            moment+=prob*(l-n*target-(1-t)*target*(j-n*t)/(t*(1-t)))
        assert moment==0
        checked+=1
    assert total==1
    return checked

def fixed(n,m):
    # Structural covariance check with rational substitute for b.
    b=Q(43,100)
    def h(i):
        return -(1-2*b)*(i==1)-2*(i==2)
    ed=et=edt=ed2=Q(0)
    for p in parts(n):
        k=len(p)
        if k>m: continue
        w=Q(fac(n)*fall(m,k),m**n*prod(fac(i) for i in p)*prod(fac(i) for i in Counter(p).values()))
        d=p.count(1)-Q(n*(m-k),m)
        t=n*b+sum(h(i) for i in p)
        ed+=w*d
        et+=w*t
        edt+=w*d*t
        ed2+=w*d*d
    z=Q(n,m)
    v=Q(1,m)
    assert ed2==n*((1-v)**(n-1)+z*(1-v)**n+(1-v)*(1-2*v)**(n-2)*(n*(2*v)**2-1))
    def avg(N,fun):
        a=Q(1,m-1)
        return sum(comb(N,j)*a**j*(1-a)**(N-j)*fun(j) for j in range(N+1))
    assert edt-ed*et==n*(1-v)**(n-1)*(h(1)-avg(n-1,lambda i:h(i+1)-h(i))+v*(n*b+(m-1)*avg(n,h)-et))
    return 1

def counts(n,d):
    if d==1:
        yield (n,)
        return
    for i in range(n+1):
        for rest in counts(n-i,d-1):
            yield (i,)+rest

def remove(n,w):
    p=[Q(a,sum(w)) for a in w]
    b=Q(43,100)
    def weight(x):
        return fac(sum(x))*prod(a**j/fac(j) for a,j in zip(p,x))
    def H(x):
        t=n*b-(1-2*b)*x.count(1)-2*x.count(2)
        return (1,t,t*t,t**3,1/(1+t*t))
    left=[Q(0)]*5
    right=left.copy()
    risk=Q(0)
    for x in counts(n,len(p)):
        err=x.count(1)-n*sum(a for a,j in zip(p,x) if not j)
        prob=weight(x)
        risk+=prob*err**2
        for k,h in enumerate(H(x)):
            left[k]+=prob*err*h
    for x in counts(n-1,len(p)):
        prob=weight(x)
        A=[H(x[:i]+(x[i]+1,)+x[i+1:]) for i in range(len(p))]
        for k in range(5):
            avg=sum(a*h[k] for a,h in zip(p,A))
            right[k]+=n*prob*sum(a*((1+a)*h[k]-avg)
                for a,h,j in zip(p,A,x) if not j)
    assert left==right
    diag=sum(a*((1-a)**(n-1)+n*a*(1-a)**n) for a in p)
    off=sum(a*z*(1-a-z)**(n-2)*(n*(a+z)**2-1)
            for i,a in enumerate(p) for j,z in enumerate(p) if i!=j)
    assert risk==n*(diag+off)
    return 1

if __name__=='__main__':
    print('Conditional profile identities:',sum(dust(n,m,t) for n in range(1,14)
          for m in range(1,12) for t in (Q(1,7),Q(2,5),Q(5,6))))
    print('Uniform risk and covariance models:',sum(fixed(n,m) for n in range(2,14)
          for m in range(2,15)))
    laws=[(1,), (0,1), (1,9), (1,3,5), (2,2,1,0), (1,2,3,14), (1,2,3,4,5)]
    print('Risk and five removal tests per model:',sum(remove(n,w) for w in laws
          for n in range(2,10)))
    mp.mp.dps=60
    b=mp.lambertw(2)/2
    K=b+b*b
    c=b*(3*b-1)
    C=-mp.airyaizero(1)*(4*c*c)**(mp.mpf(1)/3)
    print('K, c, C, c/sqrt(K):',*(mp.nstr(y,28) for y in [K,c,C,c/mp.sqrt(K)]))
    assert abs(mp.airyai(-C/(4*c*c)**(mp.mpf(1)/3))) < mp.mpf('1e-50')
    def h(v):
        return (1-(1+v)*mp.exp(-v))/v**2
    for v in map(mp.mpf, ['0.01','0.5','1','3','10']):
        assert abs(-mp.diff(lambda t:t*t*mp.diff(h,t),v)+(2+v*v)*h(v)-1)<mp.mpf('1e-45')
    print('Airy zero and auxiliary differential equation checks passed.')
