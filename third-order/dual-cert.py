"""Scalar upper certificate by the discrete Dirichlet inequality."""
from decimal import Decimal as D,getcontext
getcontext().prec=60
def vec(s):return list(map(D,s.split()))
m=vec('.4157691754013096 .9565626261575849 1.5811686083852001 2.287473614919067 3.1170311713247374 4.2256545148874265 6.237188111888531 50')
x=vec('0 1.9063921616971145 3.628936434158564 5.240382559762315 6.788059055606191 8.326864695653663 9.96625478692401 12.548929078748724')
norm=D('.398942280401432677939946059934381868475858631164934657665925')
y=[D(i)/100 for i in range(-800,901)]
Q=[(50*norm*sum(w*(-(t-a)**2/2).exp() for a,w in zip(x,m))).sqrt() for t in y]
s=[100*(v-u) for u,v in zip(Q,Q[1:])]
H=[(v-u)/q for u,v,q in zip([D(0)]+s,s+[D(1)],Q)]
F=2*Q[-1]-9-sum(v*v for v in s)/100
print('F, sum abs H',F,sum(map(abs,H)),flush=True)
assert Q[-1]-9<D('3.347810')
assert F<D('3.3478115') and sum(map(abs,H))<44
ph=[norm*(-D(i*i)/20000).exp() for i in range(2801)]
def check(coeff,a,b):
 lo=hi=coeff[-1]
 for v in coeff[-2::-1]:
  l=lo*a,lo*b,hi*a,hi*b
  lo,hi=min(l)+v,max(l)+v
 if hi<D('1.599e-9'):return
 assert b-a>D('1e-12'),(lo,hi)
 check(coeff,a,(a+b)/2);check(coeff,(a+b)/2,b)
for i in range(5,2000,10):
 coeff=[D(0)]*10
 for k,h in enumerate(H):
  d=k-800-i
  r=h*ph[abs(d)];prev=D(0);u=D(d)/100
  for j in range(10):
   coeff[j]+=r
   r,prev=(u*r-prev)/(j+1),r
 check(coeff,D('-.05'),D('.05'))
print('Gaussian potential < 1.6e-9 on [0,20].')
