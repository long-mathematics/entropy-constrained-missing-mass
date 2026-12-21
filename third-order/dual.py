import numpy as np
from scipy.optimize import minimize
from scipy.special import ndtr
from scipy.signal import find_peaks
def solve(h=.05,R=9,n=8):
 t=np.arange(round(-8/h),round(R/h)+1)*h
 def ev(v,report=False):
  w=v[:n]*50;u=np.r_[0.,v[n:]]
  d=t[:,None]-u
  p=np.exp(-.5*d*d)/np.sqrt(2*np.pi)
  Q=np.sqrt(p@w)
  slope=np.diff(Q)/h
  F=2*Q[-1]-R-h*(slope@slope)
  H=np.diff(np.r_[0.,slope,1.])/Q
  if report:return F,H,Q
  return -F,-np.r_[50*(H@p),((H@(p*d))*w)[1:]]
 u=np.r_[0,1.9,3.6,5.2,6.7,8.1,9.5,11.,12.4,14.,15.4,17]
 v=np.r_[1.6*(u[:n]+3.34)**2/50,u[1:n]]
 res=minimize(ev,v,jac=True,method='L-BFGS-B',bounds=[(.01,50)]*n+[(0,R+4)]*(n-1),options=dict(maxiter=5000,ftol=1e-15,gtol=1e-13,maxcor=40))
 F,H,Q=ev(res.x,True)
 u=np.arange(0,R+11,.005)
 f=H@np.exp(-.5*(t[:,None]-u)**2)/np.sqrt(2*np.pi)
 print('F',F,'n',n,'h',h,'R',R,res.nit,'theta',res.x,'max',max(f),'peaks',[(u[j],f[j]) for j in find_peaks(f)[0]], 'last',H[-1],flush=True)
 return t,H,Q,res.x
if __name__=='__main__':
 for n in [6,7,8,9]:solve(n=n)
