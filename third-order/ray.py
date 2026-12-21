import numpy as np, math
x=.8526055020137255;b=x/2;sm=.6020547722070006;sp=.6320729025001462
def ray(z):
 n=np.arange(1,75,dtype=float)
 L=np.sqrt(np.array([float(math.factorial(int(i)+3)) for i in n])*b*x**(n+2))
 C=np.zeros((78,74))
 for j in range(74):
  for k,v in [(j+4,1),(j+3,-2*x),(j+2,x*x)]: C[k,j]=np.sqrt(float(math.factorial(k))*b*x**(k-1))*v/L[j]
 U=z**n/L
 G=np.expm1(z-x)-(z-x)
 cost=G/(z-x)**2
 r=np.linalg.solve(C.T@C,U)
 a=np.sqrt(U@r); k=2*b*x**3*r[0]/L[0]
 return k/a/sm,(cost+k)/a/sm, np.linalg.cholesky(C.T@C).T@r/a
if __name__=='__main__':
 for z in [.001,.05,.1,.2,.3,.4,.5,.6,.7,.8,1,1.5,2,3]:
  h,g,r=ray(z);print(z,h,g,r[:3])
