"""Closed-set count and first/last mask decoder. All lengths are integer nanometres.

Leaf numbers start at 1 from the first Cu face. Bit 0 is leaf 1.
No endpoint is represented by (0, 0). Missing data is represented by None.
Requires external dimensional, coverage and acquisition assurance.
"""
from fractions import Fraction as Q
from pathlib import Path
import csv,json
HERE=Path(__file__).resolve().parent
LEAF=(11700,85200,12000,75600,16300)
PET=25000
G=40000
R=2000
NORMAL=1
ERR=2000

def base(n):
    return n*sum(LEAF)+(n-1)*PET

def bounds(n,k,error_nm=ERR):
    """All possible total readings for this count, including endpoint ties."""
    assert type(n)==int and type(k)==int and type(error_nm)==int
    assert n>=1 and 0<=k<=n and error_nm>=0
    b=base(n)
    assert b%100==0
    center=b+G*k
    radius=b//100*NORMAL+k*R+error_nm
    return center-radius,center+radius

def count_options(n,reading_nm,error_nm=ERR,*,contract=False):
    if (contract is not True or type(n)!=int or n not in (3,4,5) or
        type(error_nm)!=int or error_nm<0 or type(reading_nm)!=int or reading_nm<0):return ()
    opts=[]
    for k in range(n+1):
        lo,hi=bounds(n,k,error_nm)
        if lo<=reading_nm<=hi:opts.append(k)
    return tuple(opts)

def endpoints(mask):
    if not mask:return (0,0)
    return ((mask & -mask).bit_length(),mask.bit_length())

def survivors(n,reading_nm,ends,error_nm=ERR,*,contract=False):
    """Filter by one independently established pair of endpoint indices."""
    counts=count_options(n,reading_nm,error_nm,contract=contract)
    if not counts or type(ends)!=tuple or len(ends)!=2 or any(type(a)!=int for a in ends):
        return ()
    return tuple(h for h in range(1<<n) if h.bit_count() in counts and endpoints(h)==ends)

def robust_panel_count(n,bursts,*,model=False,metrology=False):
    """Nine 16-shot bursts in corrected nanometres. Extra gates only remove results.
    The median needs 9/16 covered reads per site. Count is common, not thickness.
    This is a proposed commissioning mode; it sets no speed guarantee.
    """
    if model is not True or metrology is not True:return ()
    if type(n)!=int or n not in (3,4) or type(bursts) not in (list,tuple) or len(bursts)!=9:return ()
    kept=set(range(n+1))
    med=[]
    for burst in bursts:
        if type(burst) not in (list,tuple) or len(burst)!=16:return ()
        if any(type(y)!=int or not 600000<=y<=1100000 for y in burst):return ()
        if max(burst)-min(burst)>2000:return ()
        v=sorted(burst)[7]
        med.append(v)
        kept.intersection_update(count_options(n,v,contract=True))
    if max(med)-min(med)>4000:return ()
    return tuple(kept) if len(kept)==1 else ()

def critical(n):
    """First common radius as an exact rational in nm at the prescribed spreads."""
    return max(Q(0),Q(G-(2*n-1)*R,2)-Q(base(n),100))

def verify():
    if not __debug__:raise RuntimeError("Do not disable checks")
    assert sum(LEAF)==200800 and [base(n) for n in (3,4,5)]==[652400,878200,1104000]
    assert survivors(4,998200,(1,4))==()
    assert survivors(4,998200,(1,4),contract=True)==(11,13)
    assert survivors(4,878200,(0,0),contract=True)==(0,)
    for x in (None,-1,878200.,True,'878200',10**100):
        assert count_options(4,x,contract=True)==()
    shots=[[998200]*16 for _ in range(9)]
    valid=dict(model=True,metrology=True)
    assert robust_panel_count(4,shots)==()
    assert robust_panel_count(4,shots,**valid)==(3,)
    shots[0][:7]=[996200]*7
    assert robust_panel_count(4,shots,**valid)==(3,)
    shots[0][0]-=1
    assert robust_panel_count(4,shots,**valid)==()
    assert robust_panel_count(4,[[0]*16]*9,**valid)==()
    assert robust_panel_count(4,[[998200]*16]*8,**valid)==()
    out={}
    lines=[]
    for n in (3,4,5):
        b=base(n)
        iv=[bounds(n,k) for k in range(n+1)]
        spacings=[v[0]-u[1] for u,v in zip(iv,iv[1:])]
        # A collision with the SAME first/last at the sharp radius.
        k=n-1
        a=bounds(n,k,0)[1]
        c=bounds(n,n,0)[0]
        assert critical(n)==max(0,Q(c-a,2))
        y=(a+c)//2
        e=int(critical(n))
        assert y%40==0
        assert count_options(n,y,e,contract=True)==(k,n)
        assert (2**n-1-2,2**n-1) == tuple(h for h in survivors(n,y,(1,n),e,contract=True) if h in (2**n-1-2,2**n-1))
        if e:
            assert min(bounds(n,t+1,e-1)[0]-bounds(n,t,e-1)[1] for t in range(n))>0
        out[n]=dict(nominal_solids_nm=b,intervals_nm=iv,adjacent_gaps_nm=spacings,
                    first_error_collision_nm=e,common_record_nm=y,
                    critical_solid_fraction=str(Q(G-(2*n-1)*R-2*ERR,2*b)),
                    critical_gap_halfwidth_nm=str(Q(G-2*(b//100)-2*ERR,2*n-1)))
        if n==5:
            assert a==1283040 and c==1282960 and y==1283000
            continue
        # Monotone membership plus disjoint intervals proves uniqueness for all
        # continuous points. Enumerate all 40 nm grid points as a second check.
        assert min(spacings)>0
        checked=0
        for t,(lo,hi) in enumerate(iv):
            for m in range(((lo+39)//40)*40,hi+1,40):
                assert count_options(n,m,contract=True)==(t,)
                checked+=1
        out[n]['checked_codewords']=checked
        unique=[]
        for h in range(1<<n):
            k=h.bit_count()
            ends=endpoints(h)
            lo,hi=iv[k]
            keep=survivors(n,lo,ends,contract=True)
            assert h in keep and keep==survivors(n,hi,ends,contract=True)
            if len(keep)==1: unique.append(h)
            lines.append([n,h,*ends,k,lo,hi,"|".join(map(str,keep))])
        out[n]['unique_masks']=unique
        out[n]['ambiguous_masks']=sorted(set(range(1<<n))-set(unique))
        assert out[n]['ambiguous_masks']==([] if n==3 else [11,13])
    assert out[3]['intervals_nm'][-1][1]<out[4]['intervals_nm'][0][0]
    with (HERE/'masks.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['leaves','mask','first','last','count','lo_nm','hi_nm','survivors'])
        w.writerows(lines)
    (HERE/'verified.json').write_text(json.dumps(out,indent=2)+'\n')
    for n,d in out.items():
        print(n,d['nominal_solids_nm'],min(d['adjacent_gaps_nm']),
              d['first_error_collision_nm'],d['common_record_nm'],d.get('ambiguous_masks','-'))
if __name__=='__main__':verify()
