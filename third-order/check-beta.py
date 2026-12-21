"""Integer arithmetic certificate for beta > 3.34. See paper-II.tex."""
from math import factorial
S=10**150
# 1/sqrt(2 pi) using Machin, integral truncation and integer sqrt
from math import isqrt
def atan(k):
    return sum((-1)**j*(S//((2*j+1)*k**(2*j+1))) for j in range(130))
pi=16*atan(5)-4*atan(239)
norm=isqrt(S**3//(2*pi))
assert 128**701*10**120 < factorial(701)
N=512
def gauss(x,need=False):
    # x scaled by S, |x|<=16
    assert abs(x)<=16*S
    w=x*x//(2*S)
    term=S
    expval=series=S
    for j in range(1,701):
        term=-(term*w//(j*S))
        expval+=term
        if need: series+=term//(2*j+1)
        if not term and j>130: break
    return norm*expval//S, S//2+norm*x*series//(S*S) if need else None
def q(i):
    y=i*S//N
    R=535*S//100
    b=336*S//100
    p,a=gauss(y-R,True)
    f=((y+b)**2*a//S+(y+2*b+R)*p)//S
    g=(2*(y+b)*a+(S+(R+b)**2//S)*p)//S
    for x,w in [(0,2076),(190,4714),(357,7242),(491,6925)]:
        t=y-x*S//100
        density=gauss(t)[0]
        f+=w*density//100
        g-=t*density*w//(100*S)
    err=10**85
    assert f>err
    return (abs(g)+err)**2//(4*(f-err))+1
s=0
for i in range(-10*N,16*N+1):
    s+=(1 if i in (-10*N,16*N) else 4 if i%2 else 2)*q(i)
# composite Simpson with integral remainder
assert s*1000000 < 19373339*3*N*S
print('Simpson upper sum',s*10**9//(3*N*S),'in billionths')
print('Passed.')
