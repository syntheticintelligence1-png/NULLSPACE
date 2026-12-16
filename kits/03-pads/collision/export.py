"""Generate a dyadic finite port model and approximate solution centers."""
from models import h,np
from integer_check import blocks,getS,propose
def emit(ct,mod):
    ids,area,mean,patch=ct
    with np.load('pairs.npz') as a:
        G=np.rint((1/a['z'])*(1<<50)).astype(np.int64)
        Y=np.empty((6,2,2,10,601),np.int64)
        meta=list(zip(a['location'],a['volume']))
    pieces={}
    for j,((p,_),B) in enumerate(patch):
        p=p.ravel()
        m=mean[p,j]
        M=B+area[j]*np.outer(m,m)
        D=np.rint((M+M.T)*2**61).astype(np.int64)
        D+=np.eye(len(M),dtype=np.int64)*1024
        pieces['id%d'%j]=p
        pieces['M%d'%j]=D
    blk=list(blocks(pieces))
    for row,(loc,ml) in enumerate(meta):
        for f in [0,1]:
            S=np.array([mod[f,label,loc,ml][:-1,:-1] for label in ['H','I']])
            i,j=np.triu_indices(581)
            pieces['s%d%d'%(row,f)]=np.rint((S[:,i,j]+S[:,j,i])*2**57).astype(np.int64)
            K=getS(pieces,row,f)
            for d in range(10):
                G[row,:,f,d],Y[row,:,f,d]=propose(K,blk,G[row,:,f,d],d)
        print('export',row,flush=True)
    np.savez_compressed('dyadic.npz',G=G,Y=Y,**pieces)
if __name__=='__main__':
    from models import build
    emit(*build())
