from mult import *
for z in [.25,.30,.35]:
 for R in [8,10,12]:
  v,sol=multi(z,R,3,32,.125,2,verbose=False)
  np.save('test-%s-%s'%(z,R),sol)
  print(z,R,'v',v,flush=True)
