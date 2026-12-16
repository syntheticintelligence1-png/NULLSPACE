"""Recompute the witness on a regenerated body and quantify mesh sensitivity."""
from models import build,h,np
from pathlib import Path
import json

def check(refined=False):
    ct,mod=build(22,3) if refined else build()
    data=np.load('pairs.npz')
    z=data['z']
    U=np.zeros_like(z,complex)
    log={}
    rows=[]
    assert np.array_equal(data['I'],h.I) and np.array_equal(data['freq'],h.FREQ)
    assert z.min()>=.0005 and z.max()<=.5
    for i,(loc,ml) in enumerate(zip(data['location'],data['volume'])):
        for s,label in enumerate(data['label']):
            for f in [0,1]:
                S=mod[f,label,loc,ml]
                for d in range(10):
                    U[i,s,f,d]=h.measurement(S,ct,z[i,s,f,d],h.I[d,:,None],log).ravel()
    t=np.take_along_axis(U,h.PASS[None,None,None,:,:],axis=-1)
    Y=t[...,1:]-t[...,:1]
    log['max_raw_replay_difference_V']=abs(U-data['U']).max()
    log['max_passive_replay_difference_V']=abs(Y-data['Y']).max()
    if not refined:
        assert max(log.values())<1e-10
        # Regeneration check for dyadic stiffness and mass data.
        with np.load('dyadic.npz') as db:
            for i,(loc,ml) in enumerate(zip(data['location'],data['volume'])):
                for f in range(2):
                    r,c=np.triu_indices(581)
                    S=np.stack([mod[f,label,loc,ml][:-1,:-1] for label in ['H','I']])
                    assert np.array_equal(db['s%d%d'%(i,f)],np.rint((S[:,r,c]+S[:,c,r])*2**57))
            for j,((p,_),B) in enumerate(ct[3]):
                p=p.ravel()
                assert np.array_equal(db['id%d'%j],p)
                m=ct[2][p,j]
                M=B+ct[1][j]*np.outer(m,m)
                assert np.array_equal(db['M%d'%j],np.rint((M+M.T)*2**61)+np.eye(len(M))*1024)
            log['max_relative_center_change']=abs(z*db['G']/2.**50-1).max()
    norm=np.linalg.norm
    for i in range(6):
        row=dict(pair=i)
        for k,X in [('raw',U),('passive',Y)]:
            a,b=X[i]
            row[k+'_radius']=norm(a-b)/(norm(a)+norm(b))
            row[k+'_peak_gap_V']=abs(a-b).max()
            row[k+'_max_drive_radius']=np.max(norm(a-b,axis=-1)/(norm(a,axis=-1)+norm(b,axis=-1)))
        rows.append(row)
    log['pairs']=rows
    file='replay_fine.json' if refined else 'replay.json'
    Path(file).write_text(json.dumps(log,indent=2)+'\n')
    print(log)
if __name__=='__main__':
    import sys
    check('--fine' in sys.argv)
