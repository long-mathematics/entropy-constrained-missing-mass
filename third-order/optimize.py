from ray import *
from scipy.special import ndtr,roots_hermitenorm,roots_legendre
from scipy.optimize import minimize
def problem(z=.4,R=6,dy=.125,n=32,extra=10,dim=1):
 lam,g,_=ray(z)
 N=round((R+extra+10)/dy)
 t=np.linspace(-10,R+extra,N+1)[:,None]
 wt=np.ones_like(t)*dy;wt[[0,-1]]*=.5
 a,wa=roots_hermitenorm(n);wa/=np.sqrt(2*np.pi)
 if dim==2:
  wa=(wa[:,None]*wa).ravel()
  a=np.stack(np.meshgrid(a,a),-1).reshape(-1,2)
 else:a=a[:,None]
 W=wt*wa
 v=t-R;p=np.exp(-v*v/2)/np.sqrt(2*np.pi);H=ndtr(v)
 F0=H;F1=t*H+p;F2=t*t*H+(t+R)*p
 G0=p;G1=H+R*p;G2=2*t*H+(1+R*R)*p
 T=t[-1,0]
 # tail cut T: subtract score deficit integrally via quadrature 1/t
 r,w=roots_legendre(18);q=(r[:,None]+1)/(2*T);w=w[:,None]/(2*T)*wa
 def obj(m,Y,Z,pr,B,L,mi=None):
  # unnormalized terminal weights pr, locations vectors L, gains mi
  if mi is None:mi=np.array([lam])
  A=pr.sum()
  D=t-Y;P=np.exp(-D**2/2)/np.sqrt(2*np.pi);G=-D*P
  E=np.exp(Z@a.T-(Z*Z).sum(1)[:,None]/2)
  E2=np.exp(L@a.T-(L*L).sum(1)[:,None]/2)
  J=np.array([pr,2*B*pr,pr*B*B])@E2
  f=(P*m)@E+F2*J[0]+F1*J[1]+F0*J[2]
  fp=(G*m)@E+G2*J[0]+G1*J[1]+G0*J[2]
  s=fp/f;U=-.25*W*s*s;V=.5*W*s
  # deficit=(J0 J2-J1^2/4)/(J0 t²+J1 t+J2)
  den=J[0]+J[1]*q+J[2]*q*q
  di=(J[0]*J[2]-.25*J[1]**2)/den
  loss=(.25*np.sum(W*fp*s)-T*A-pr@(2*B+L@mi)-np.sum(w*di))/A
  F=U@E.T;GG=V@E.T
  dm=(P*F+G*GG).sum(0)
  dY=((-G)*F+(P-D*D*P)*GG).sum(0)*m
  dE=(P.T@U+G.T@V)*E*m[:,None]
  dZ=dE@a-Z*dE.sum(1)[:,None]
  M=np.stack([(u*U+v*V).sum(0)-np.sum(w*(d-di*l)/den,0) for u,v,d,l in [(F2,G2,J[2],1),(F1,G1,-.5*J[1],q),(F0,G0,J[0],q*q)]])
  dE2=(M[0]+2*B[:,None]*M[1]+B[:,None]**2*M[2])*E2
  dp=dE2.sum(1)-T-2*B-L@mi-loss
  dB=2*pr*((E2*(M[1]+B[:,None]*M[2])).sum(1)-1)
  dL=(dE2@a-L*dE2.sum(1)[:,None]-mi)*pr[:,None]
  return loss,[d/A for d in [dm,dY,dZ,dp,dB,dL]]
 return obj,lam,g

def run(z,R=6,K=1,n=32,dy=.125,init=None,verbose=False):
 obj,lam,g=problem(z,R,dy,n)
 Y=np.r_[0,1.90,3.57,4.91,np.arange(6,R,1.)];M=len(Y)
 m=np.r_[20.76,47.14,72.42,69.25,(Y[4:]+3.36)**2]
 def fun(x,pr=False):
  m,Y,Z,p,B,L=np.split(x,[M,2*M,3*M,3*M+K,3*M+2*K])
  Z=Z*.1;Y=Y+g*Z
  l,(dm,dY,dZ,dp,dB,dL)=obj(m*50,Y,Z[:,None],p,B,L[:,None]*.15)
  if pr:print('value',-l*sm,'normalized',-l,'z',z,'R',R,'K',K,'iters',res.nit,'err',np.max(np.abs(res.jac[res.x>1e-6])),flush=True);print(np.array([m*50,Y,Z]).T,np.array([p/p.sum(),B,L*.15]).T,flush=True)
  return l,np.r_[dm*50,dY,(dZ[:,0]+g*dY)*.1,dp,dB,dL[:,0]*.15]
 if init is None:init=np.r_[m/50,Y-.1*g*(Y>0),1.*(Y>0),np.ones(K)/K,np.ones(K)*3.35,np.linspace(1.,4.,K)]
 bounds=[(0,None)]*M+[(0,R)]*M+[(0,10)]*M+[(.0001,3)]*K+[(1,6)]*K+[(0,R/g/.15)]*K
 res=minimize(fun,init,method='L-BFGS-B',jac=True,bounds=bounds,options=dict(ftol=1e-15,gtol=1e-10,maxiter=3000,maxcor=40))
 if verbose:fun(res.x,True)
 return -res.fun*sm,res.x
if __name__=='__main__':
 for z in [.2,.3,.4,.5,.6,.8,1,1.5]:
  run(z,verbose=True)
