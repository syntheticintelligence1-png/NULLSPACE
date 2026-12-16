"""Probe the exactly specified nine-disk local design at positive h.

The point-limit certificate is in minimal.py. These separate floating-point
checks use a truncated disk and multipole model, and prove no finite-h bound.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
lab=(here if (here/'lab2').is_dir() else here.parent)/'lab2'
sys.path.insert(0,str(lab))
from invert import Halfspace,jac_data,np
from minimal import model,currents
sites,x=model(1)
D=np.array(currents(9,126),dtype=float).T
D/=abs(D).sum(axis=0,keepdims=True)
sites=np.asarray(sites)[:,:2]
z=np.geomspace(.005,.5,9)
print('9 disks. Nominal center (0,0,1), contrast 0.37, bulk 1.04. Static z=.005 through .5.')
print('Raw Jacobian columns x,y,depth,log R,kappa,alpha,z1 ... z9. Projection removes alpha and z.')
print('h        R      degrees    rank     s_max       s_min       projected_min    projected_cond')
for h in [.1,.05,.025]:
    for n in [(6,9,6,20),(10,12,8,28)]:
        m=Halfspace(*n,h,sites,azshift=.20)
        for R in [.32,.16,.08,.04]:
            p=np.r_[x[0],R,.37,1.04,z]
            Y,J=jac_data(m,D,p)
            J[:,3]*=R
            Q=np.linalg.qr(J[:,5:])[0]
            B=J[:,:5]-Q@(Q.T@J[:,:5])
            s=np.linalg.svd(J,compute_uv=False)
            t=np.linalg.svd(B,compute_uv=False)
            print('%6.3f %6.3f  (%2d,%2d)     %2d   %11.4e %11.4e %13.5e     %12.4g'%(h,R,n[0],n[1],np.linalg.matrix_rank(J),s[0],s[-1],t[-1],t[0]/t[-1]))
