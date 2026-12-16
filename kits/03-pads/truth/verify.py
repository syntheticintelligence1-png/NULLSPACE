"""Consistency of saved arrays. Run with unoptimized Python and NumPy."""
from pathlib import Path
import json
import numpy as np

def check():
    if not __debug__:
        raise RuntimeError('Assertions disabled')
    with np.load('scans.npz') as a, np.load('operators.npz') as o:
        U,Y,I,p,Z=a['U'],a['Y'],a['I'],a['passive'],a['z']
        R=o['R']
        assert U.shape==(416,2,10,20) and Y.shape==(416,2,10,17)
        assert R.shape==(208,2,20,20)
        assert len(json.loads(Path('bodies.json').read_text()))==16
        assert np.array_equal(a['freq'],o['freq']) and np.array_equal(a['freq'],[10000,100000])
        assert np.array_equal(I.sum(axis=1),np.zeros(10))
        assert np.array_equal(p,np.array([np.where(j==0)[0] for j in I]))
        assert np.max(np.abs(U.mean(axis=-1)))<1e-12
        v=np.take_along_axis(U,p[None,None,:,:],axis=-1)
        assert np.array_equal(v[...,1:]-v[...,:1],Y)
        assert np.all(np.real(Z)>0)
        assert np.allclose(np.abs(Z).min(axis=-1),.0005)
        assert np.allclose(np.abs(Z).max(axis=-1),.0005*a['spread'][:,None,None])
        assert np.max(np.abs(a['volume']-a['actual_ml']))<.02
        assert np.allclose(np.abs(o['z'][...,0]),.0005) and np.allclose(np.abs(o['z'][...,1:]),.5)
        assert np.max(np.abs(R-R.swapaxes(-1,-2)))<1e-9
        assert np.max(np.abs(R.sum(axis=-1)))<1e-9
        eig=np.linalg.eigvalsh((R+R.conj().swapaxes(-1,-2))/2)
        assert np.min(eig[...,1])>0 and np.max(abs(eig[...,0]))<1e-9
        for b in range(16):
            for j,spread in enumerate([100,1000]):
                s=slice(26*b+13*j,26*b+13*(j+1))
                t=slice(13*b,13*b+13)
                assert np.all(a['body'][s]==b) and np.all(a['spread'][s]==spread)
                assert np.all(Z[s]==Z[s][0])
                assert np.array_equal(a['label'][s],list('N'+'HI'*6))
                for k in ['body','location','label','volume','actual_ml','center']:
                    assert np.array_equal(a[k][s],o[k][t])
    print('416 paired scan records and 208 operator records passed consistency checks')
if __name__=='__main__':
    check()
