from optimize import *
def multi(z,R=8,K=3,n=35,dy=.125,J=2,seed=0,init=None,verbose=True):
 obj,lam,g=problem(z,R,dy,n)
 Y=np.r_[0,1.90,3.6,5.2,np.arange(6.65,R,1.17)]
 m=np.r_[20.4,46.8,77,105,1.2*(Y[4:]+3.4)**2]
 m=np.repeat(m/J,J);Y=np.repeat(Y,J);M=len(Y)
 def fun(x,pr=False):
  m,Y,Z,p,B,L=np.split(x,[M,2*M,3*M,3*M+K,3*M+2*K])
  Z=Z*.1;Y=Y+g*Z
  l,(dm,dY,dZ,dp,dB,dL)=obj(m*50,Y,Z[:,None],p,B,L[:,None]*.15)
  if pr:print('value',-l*sm,'z',z,'R',R,'K',K,'copies',J,'iters',res.nit,flush=True);print(np.array([m*50/p.sum(),Y,Z]).T,np.array([p/p.sum(),B,L*.15]).T,flush=True)
  return l,np.r_[dm*50,dY,(dZ[:,0]+g*dY)*.1,dp,dB,dL[:,0]*.15]
 if init is None:
  Z=np.minimum(Y/g,np.tile(np.linspace(0,.4,J),M//J) if J>1 else .14)
  init=np.r_[m/50,Y-Z*g,Z*10,np.ones(K)/K,np.linspace(6,0,K),np.linspace(0.5,min(3,R/g/.15),K)]
 bounds=[(0,30)]*M+[(0,R)]*M+[(0,14)]*M+[(.00001,3)]*K+[(1-R,20)]*K+[(0,R/g/.15)]*K
 res=minimize(fun,init,method='L-BFGS-B',jac=True,bounds=bounds,options=dict(ftol=5e-15,gtol=1e-10,maxiter=1900,maxcor=50))
 if verbose:fun(res.x,True)
 return -res.fun*sm,res.x
if __name__=='__main__':
 for z in [.11,.15,.25,.4,.7]:
  for J in [1,2]:
   val,v=multi(z,J=J)
   np.save('sol-%s-%d'%(z,J),v)
