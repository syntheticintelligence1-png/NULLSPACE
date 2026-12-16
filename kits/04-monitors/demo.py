"""No physical readings or scanner interfaces. Run on the extracted kit."""
from pathlib import Path
import sys
import numpy as np
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'engine'))
from bands import compile_rule,guarded_power,schedule
def inspect(ticks,powers,*,k=8.7,db=50,valid=False,closed=False,single=False):
    """'closed' means the caller has external warrant for membership in the code family."""
    if not valid:return 'INVALID',None
    if not isinstance(ticks,np.ndarray) or ticks.ndim!=1 or not len(ticks):return 'INVALID',None
    m=(len(ticks)-1).bit_length()
    guard=guarded_power(m,powers,valid=valid)
    result,codes=compile_rule(k,db,single=single)(ticks,contract=True,guard_pass=guard,limit=1 if single else None)
    if result=='UNIQUE' and not closed:return 'COMPATIBLE_ONLY',None
    return result,codes
def main():
    if not __debug__:raise ValueError('Keep assertions enabled')
    d=dict(np.load(root/'volume'/'scans.npz'))
    i=(d['k']==8.7)&(d['kind']=='model')&(d['n']==32)
    idx=np.array([np.flatnonzero(i&(d['label']==((j%8+3*(j//8))%4)))[j] for j in range(64)])
    x=d['loaded'][idx].real
    y=np.rint(100*x*(1+.003*(-1.)**np.arange(64))).astype(np.int64)
    p=np.zeros(6,np.int64)
    assert inspect(y,p)[0]=='INVALID'
    print('Unqualified input',inspect(y,p)[0])
    print('Open model',inspect(y,p,valid=True)[0])
    answer,z=inspect(y,p,valid=True,closed=True)
    assert answer=='UNIQUE' and np.array_equal(z,d['label'][idx])
    print('Covered synthetic array | 0, A, B, AB are codes 0..3')
    print(z.reshape(8,8))
    print('Capped at one fault',inspect(y,p,valid=True,single=True)[0])
    p[2]=60100
    assert inspect(y,p,valid=True,closed=True)[0]=='GUARD'
    print('Bridge control',inspect(y,p,valid=True,closed=True)[0])
    print('Aliasing control | passing a model gate without evidence can be wrong')
    for tag in ['ref0','cancel','twice','swap','extra','severe']:
        j=np.flatnonzero((d['kind']==tag)&(d['n']==32)&(d['k']==8.7))[0]
        t=np.array([round(d['loaded'][j].real*100)],np.int64)
        p=np.zeros(0,np.int64)
        print(tag, 'ticks',t[0], 'default qualified',inspect(t,p,valid=True)[0],
              'forced closed family',inspect(t,p,valid=True,closed=True))
    q=np.array([5225],np.int64)
    assert inspect(q,p,k=1,db=40,valid=True)[0]=='AMBIGUOUS'
    print('Copper at 40 dB, tick 5225 | AMBIGUOUS')
if __name__=='__main__': main()
