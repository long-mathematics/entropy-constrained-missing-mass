from optimize import *
for z in [.25,.30,.35]:
 for R in [8,10,12]:
  sol=np.load('test-%s-%s.npy'%(z,R))
  M=(len(sol)-9)//3
  m,Y,Z,p,B,L=np.split(sol,[M,2*M,3*M,3*M+3,3*M+6])
  vals=[]
  for n,dy in [(32,.125),(60,.0625),(96,.03125)]:
   obj,lam,g=problem(z,R,dy,n)
   l,_=obj(m*50,Y+g*Z*.1,Z[:,None]*.1,p,B,L[:,None]*.15)
   vals.append(-l*sm)
  print(z,R,*vals)
