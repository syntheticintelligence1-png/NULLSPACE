"""Numerical conditioning as the patch narrows, after eliminating contacts and bulk.

This checks a derivative in a truncated model, independently of aperture.py.
The nominal center is on the patch axis. Off-axis variant moves it by (0.08,−0.04).
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str((here if (here/'lab2').is_dir() else here.parent)/'lab2'))
from invert import Halfspace, jac_data, np
from minimal import model,currents

def run():
    sites=np.asarray(model(1)[0])[:,:2]
    d=np.array(currents(9,126)+[currents(9,127)[0]],float).T
    d/=abs(d).sum(axis=0,keepdims=True)
    z=np.geomspace(.005,.5,9)
    print('Disk radius = .03 * pitch. Centers (0,0,1) for two drives, (.08,-.04,1) for three.')
    print('Body coordinates x,y,depth,log R,kappa. Projected off bulk and the nine static contacts.')
    for degree in [(6,9,6,20),(10,12,8,28)]:
        for k in [2,3]:
            print('Drives',k,'truncation',degree)
            print('pitch       five descending singular values                              halving slopes')
            old=None
            for L in .5/2**np.arange(8):
                mod=Halfspace(*degree,.03*L,L*sites,azshift=.2)
                p=np.r_[([0.,0.] if k==2 else [.08,-.04]),1.,.16,.37,1.04,z]
                Y,J=jac_data(mod,d[:,:k],p)
                J[:,3]*=p[3]
                Q=np.linalg.qr(J[:,5:])[0]
                B=J[:,:5]-Q@(Q.T@J[:,:5])
                t=np.linalg.svd(B,compute_uv=False)
                slopes='' if old is None else '  '+' '.join('%6.3f'%x for x in np.log2(old/t))
                print('%10.8f '%L+' '.join('%11.4e'%x for x in t)+slopes)
                old=t
if __name__=='__main__':run()
