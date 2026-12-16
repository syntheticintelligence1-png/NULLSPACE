"""Quantify mesh sensitivity for a second mesh of the same smooth body 0."""
import csv
import numpy as np

def relative(x,y):
    return np.linalg.norm(x-y)/np.linalg.norm(y)

def diff(U,ids):
    out=np.take_along_axis(U,ids[None,None,None,:,:],axis=-1)
    return out[...,1:]-out[...,:1]

with np.load('scans.npz') as scans, np.load('refinement/body0.npz') as ref:
    assert np.all(scans['body'][:26]==0)
    assert np.allclose(ref['z'],scans['z'][[0,13]])
    assert np.all(ref['label']==scans['label'][:13])
    x=scans['U'][:26].reshape((2,13,2,10,20))
    y=ref['U']
    X=diff(x,scans['passive'])
    Y=diff(y,scans['passive'])
    assert np.array_equal(X.reshape((-1,2,10,17)),scans['Y'][:26])
    with open('refinement/comparison.csv','w') as f:
        c=csv.writer(f)
        c.writerow(['spread','location','volume_ml','rel_raw','rel_passive','rel_H_minus_I_raw','rel_H_minus_I_passive','refined_pair_relative_raw','refined_pair_relative_passive'])
        for k in range(2):
            for i in range(1,13,2):
                sl=slice(i,i+2)
                d=lambda u:u[k,i]-u[k,i+1]
                c.writerow([100*10**k,ref['location'][i],ref['volume'][i],
                        relative(x[k,sl],y[k,sl]),relative(X[k,sl],Y[k,sl]),
                        relative(d(x),d(y)),relative(d(X),d(Y)),
                        np.linalg.norm(d(y))/(np.linalg.norm(y[k,i])+np.linalg.norm(y[k,i+1])),
                        np.linalg.norm(d(Y))/(np.linalg.norm(Y[k,i])+np.linalg.norm(Y[k,i+1]))])
