"""Centered rectangle 2 x 4 mm with exact area 8 percent on all grids."""
from acoustic import problem,scatter,cos
from cases import specimen
from pathlib import Path
import numpy as np
import csv
def run():
    rows=[]
    for n,h in ((40,1),(80,2),(160,4)):
        d=(np.arange(n)+.5)/n-.5
        ids=np.abs(d)<.1
        zone=ids[:,None]&(np.abs(d)<.2)[None,:]
        assert zone.sum()*25==2*n*n
        assert np.all(zone==zone[::-1]) and np.all(zone==zone[:,::-1])
        for depth in range(4):
            L,k=specimen(1<<depth,0,'twin')
            P=problem(L,n,h,350000,interface=k)
            for side in [0,1]:
                src=[np.ones((n,n)),np.zeros((n,n))]
                a,b,err=scatter(P,src[side],src[1-side],zone)
                A,B=cos(a)/n,cos(b)/n
                peak=max(abs(A[1,1]),abs(B[1,1]))
                rows.append([n,h,depth+1,side,zone.mean(),peak,max(abs(A[2,0]),abs(B[2,0])),err["error"], A[2,0].real,A[2,0].imag,B[2,0].real,B[2,0].imag])
    assert max(x[5] for x in rows)<1e-9
    print('Null checks',len(rows),'max',max(x[5] for x in rows),'min other mode',min(x[6] for x in rows))
    with (Path(__file__).parent/'nulls.csv').open('w',newline='') as g:
        w=csv.writer(g);w.writerow('n h leaf driveID area_fraction peak11 peak20 residual Lr Li Rr Ri'.split());w.writerows(rows)
if __name__=='__main__':run()
