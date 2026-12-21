"""Decimal quadrature for a rational three-tail trial. Python 3.11+."""
from decimal import Decimal as D, getcontext
from math import factorial,comb
getcontext().prec=240
def ds(s):return list(map(D,s.split()))
pi=4*(4*sum(D(-1)**i/(2*i+1)/5**(2*i+1) for i in range(185))-sum(D(-1)**i/(2*i+1)/239**(2*i+1) for i in range(60)))
norm=1/(2*pi).sqrt()
def phi(t):return norm*(-t*t/2).exp()
def Phi(t):
 term=total=t
 for i in range(1,1000):
  term*= -t*t/(2*i)
  total+=term/(2*i+1)
 return D('.5')+norm*total
# regression norm from projection onto k>=2 orthogonal to 1,k
x=D('.8526055020137254913464724146953174668985')
b=x/2;z=D('.25')
c=b*(3*b-1);K=b+b*b;V=b*(1-(1+x)*b)/x;B=b*(1-b);A=B/V
sm=c/(K-B*A).sqrt()
u=1-b*(1+x);v=x*(1-b);w=x*x+x-b*x
r=1-(1+z)*(-z).exp();s=z*(1-(-z).exp())
a=(x*((x-2*z).exp()*((z*z/x).exp()-1-z*z/x)-(w*r*r-2*v*r*s+u*s*s)/(u*w-v*v))).sqrt()
ell=z*(b-(1-x+z)*(-z).exp())
k=c/(K-B*A)*((z-x+A)*(-z).exp()+b*((A-1)*(z-x)-A))-ell
print('noise, gain, cost ratio',sm,k/a/sm,(ell+k)/a/sm,flush=True)
assert (ell+k)/a/sm<D('7.1041') and k/a/sm>D('.31728922') and sm>D('.6020547722')
gain=D('.31728922')
m=ds('20.34358 24.58853 22.56022 45.67466 30.82170 68.39506 37.69298 79.61828 44.15785 60.41967 35.97328')
Y=ds('0 1.97546 1.8231 3.59581 3.63090 5.14353 5.22781 6.56239 6.58588 7.66485 7.63140')
Z=ds('0 0 .25661 .02463 .35864 .04636 .40030 .04752 .41030 .05373 .41824')
L=ds('.04374 .39345 .86530');B=ds('5.01483 1.87913 -1.27482');P=ds('.442036 .541584 .016380')
assert sum(P)==1
assert all(t>=D('7.1041')*a for t,a in zip(Y+[8,8,8],Z+L))
T=20
def rule():
 for seed in ds('.14887 .43340 .6794 .86506 .97391'):
  t=seed
  for _ in range(10):
   p,q=D(1),t
   for i in range(2,11):
    p,q=q,((2*i-1)*t*q-(i-1)*p)/i
   der=10*(p-t*q)/(1-t*t)
   t-=q/der
  for a in [t,-t]:
   assert abs(q)<D("1e-200") and abs(der)>1
   yield (1+a)/2,1/((1-a*a)*der*der)
nodes=list(rule())
for j in range(20):
 assert abs(sum(w*t**j for t,w in nodes)-1/D(j+1))<D('1e-85')
# analytic integration of tail deficit with expansion about t+3
rows=[];deficit=0
for i in range(-35,36):
 h=i*D('.4')
 M=[u*phi(h-v) for u,v in zip(m,Z)]
 C=[p*phi(h-v) for p,v in zip(P,L)]
 j0=sum(C);j1=sum(c*d for c,d in zip(C,B));j2=sum(c*d*d for c,d in zip(C,B))
 rows.append((M,j0,j1,j2))
 q=(j1-3*j0)/j0;r=(j2-6*j1+9*j0)/j0
 s=0
 for n in range(32):
  for j in range(n+1):
   s+=(-1)**n*comb(n,j)*(2*q)**(n-j)*r**j/(D(T+3)**(n+j+1)*(n+j+1))
 deficit+=(j2-j1*j1/j0)*s
deficit*=D('.4')
def energy(t):
 y=t-8;p=phi(y);h=Phi(y)
 f2=t*t*h+(t+8)*p;f1=t*h+p
 g2=2*t*h+65*p;g1=h+8*p
 F=[phi(t-w) for w in Y];G=[f*(w-t) for w,f in zip(Y,F)]
 out=0
 for M,J,H,Q in rows:
  f=J*f2+2*H*f1+Q*h+sum(a*b for a,b in zip(M,F))
  g=J*g2+2*H*g1+Q*p+sum(a*b for a,b in zip(M,G))
  assert f>D('1e-90')
  out+=g*g/f
 return out/10
S=0
for j in range(-120,200):
 for y,w in nodes:S+=energy((j+y)/10)*w/10
val=T-S+deficit+sum(p*(2*b+gain*l) for p,b,l in zip(P,B,L))
print('energy, tail correction, conservative value',S,deficit,val*D('.6020547722'))
assert (val-D('.0000001'))*D('.6020547722')>D('2.038677')
