"""Simulate Drifting Grid measurements and recover a fault from raw perimeter data.

Uses independent sparse circuit solves for every damaged network. The sensor
does not use intact voltage data. The optional fourth voltage difference
uses the two consecutive noncorner nodes (1,0) and (2,0), so n >= 4.
This is a floating point check for noiseless synthetic data.
"""
import numpy as np
from scipy.sparse import coo_matrix, csc_matrix
from scipy.sparse.linalg import spsolve, factorized

def geometry(n):
    y, x = np.divmod(np.arange(n*n), n)
    edges = [(i, i+step) for i in range(n*n) for step, ok in
             [(1, x[i]<n-1), (n, y[i]<n-1)] if ok]
    rows = np.ravel(edges)
    cols = np.repeat(np.arange(len(edges)), 2)
    inc = coo_matrix((np.tile([-1.,1.],len(edges)),(rows,cols)),
                     shape=(n*n,len(edges))).tocsc()
    return x,y,edges,(inc@inc.T).tocsc()

def incidence(n,edge):
    b=np.zeros(n*n)
    b[list(edge)]=[-1.,1.]
    return b

def instrument(n):
    if n < 4: raise ValueError("Fourth pickup requires n >= 4")
    x,y,edges,L=geometry(n)
    m=n-1
    U,P,V,Q=x+y,x-y,x*x-y*y,2*x*y-m*(x+y)
    patterns=np.stack([L@U/(4*n),L@P/(4*n),L@V/(4*n*n),L@Q/(4*n*n),
                       L@(V+2*m*Q)/(8*n**3)])
    internal=(x>0)&(y>0)&(x<m)&(y<m)
    assert (patterns[:,internal]==0).all()
    assert np.allclose(patterns.sum(axis=1),0)
    assert (np.abs(patterns).sum(axis=1)<=1+1e-14).all()
    # The receiver can precompute this factorization on the unit mesh.
    solve=factorized(L[:-1,:-1].tocsc())
    def edge_from_digits(A,B):
        assert A%2==1
        i=(A-1)//2+n*B if A>0 else B+n*((-A-1)//2)
        return i,i+(1 if A>0 else n)
    def decode(s1,s2,s3):
        A=round(n*s2/abs(s1))
        B=round((n*s3/abs(s1)+m)/2)
        return edge_from_digits(A,B)
    def decode_two(s1,sJ):
        code=round(2*n*n*sJ/abs(s1))+2*m*m
        B=(code+2*m)//(4*m)
        return edge_from_digits(code-4*m*B,B)
    def parameters(loc,s1,s4):
        a=16*n*n*abs(s1)
        b=incidence(n,loc)
        p=np.r_[solve(b[:-1]),0.]
        c=1/(4*n*s4-a*(p[2]-p[1]))
        return c,a*c/(1+a*c*(b@p))
    return L,edges,patterns,decode,decode_two,parameters

def simulate(n,L,drive,edge,c,loss,offset,contact):
    # Rebuild the damaged Laplacian and enforce a grounded voltage.
    col=csc_matrix(incidence(n,edge)[:,None])
    M=c*(L-loss*(col@col.T))
    z=np.r_[spsolve(M[:-1,:-1],drive[:-1]),0.]
    assert np.linalg.norm(M@z-drive,np.inf)<1e-11
    return z+offset+contact*drive

def run(n=20):
    rng=np.random.default_rng(179)
    L,edges,patterns,decode,packed,parameters=instrument(n)
    drive=patterns[0]
    err=np.zeros(2)
    count=0
    for edge in edges:
        for loss in (1., rng.uniform(.1,1.)):
            c=rng.uniform(.4,3.)
            z=simulate(n,L,drive,edge,c,loss,rng.uniform(-2.,2.),rng.uniform(0.,5.))
            s1,s2,s3,sJ=patterns[1:]@z
            loc=decode(s1,s2,s3)
            loc2=packed(s1,sJ)
            assert loc==loc2==edge
            values=parameters(loc,s1,z[2]-z[1])
            err=np.maximum(err,np.abs(np.array(values)-[c,loss]))
            if n==20 and edge==(151,171) and loss!=1:
                print(f'Example from (11,7) to (11,8) with c={c:.8f}, loss={loss:.8f}')
                print('Raw s1, s2, s3, sJ, s4',*(f'{s:.12g}' for s in (s1,s2,s3,sJ,z[2]-z[1])))
                print('Inferred endpoint IDs',loc,'recovered c and loss',*(f'{v:.8f}' for v in values))
            count+=1
    assert err.max()<1e-8
    print(f'{n} x {n} | {count} direct solves | both location decoders correct on all cases')
    print(f'Maximum absolute parameter errors | conductivity {err[0]:.3g} | fractional loss {err[1]:.3g}')

if __name__=='__main__':
    for size in [4,5,10,20,31]:
        run(size)
