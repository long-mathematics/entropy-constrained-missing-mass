"""Independent numerical and finite algebra checks. Python 3 and mpmath."""
import mpmath as m
from fractions import Fraction as F
from itertools import permutations
from math import factorial,prod
m.mp.dps=55
x=m.lambertw(2)
b=x/2
K=b+b*b
c=b*(3*b-1)
V=b*(1-(1+x)*b)/x
B=b*(1-b)
def W(k):return int(k==1)-x*int(k==0)-b*(k-x)
def X(k):return int(k>0)-(1-b)-b*(k-x)
def Y(k):return b*k-(1-x)*int(k==1)-2*int(k==2)
def U(k):return 2*x*x*int(k==2)-12*x*int(k==3)+24*int(k==4)
def dot(f,g):return sum(f(i)*g(i)*b*x**i/factorial(i) for i in range(85))/x
for f,g,r in [(W,W,K),(X,X,V),(W,X,B),(Y,W,c),(Y,X,0),
              (Y,U,-2*b*x**3),(W,U,0),(X,U,0)]:
    assert abs(dot(f,g)-r)<m.mpf('1e-48')
lo=c/m.sqrt(K-B*B/V)
hi=m.sqrt(dot(Y,Y))
a=B/V
z=m.mpf(2)
ratio=c/(K-B*a)*((z-x+a)*m.exp(-z)+b*((a-1)*(z-x)-a))/(z*(b-(1-x+z)*m.exp(-z)))
assert ratio>1 and c*(a-1)/(K-B*a)>4
T=m.findroot(lambda t:m.exp(t*t/4)-1-t*t/2,2.2)
upper=4/(T**3*m.exp(-T*T/2)+m.quad(lambda s:s*s*m.exp(-s*s/2),[T,m.inf]))
for name,val in [('sigma-',lo),('sigma+',hi),('z=2 ratio',ratio),('obstacle',upper),('outer lower',lo*m.mpf('3.34229')),('outer upper',hi*upper)]:
    print(name,m.nstr(val,24))
# Exact conditional assignment likelihood for small padded profiles
for counts in [(2,1,1,0,0),(3,2,1,1,0),(1,1,1,1,1)]:
    n=sum(counts)
    probs=[F(1,10),F(1,10),F(3,10),F(1,4),F(1,4)]
    exact=sum(prod((5*p)**k for p,k in zip(perm,counts)) for perm in permutations(probs))/120
    weights=[[(p/probs[-1])**k for k in counts] for p in probs[:3]]
    norm=[sum(w) for w in weights]
    distinct=sum(prod(weights[i][k]/norm[i] for i,k in enumerate(inds)) for inds in permutations(range(5),3))
    alt=(5*probs[-1])**n*prod(t/5 for t in norm)*distinct/F(60,125)
    assert exact==alt
print("All checks passed.")
