"""Exact integer comparison against precompiled acoustic enclosures. No lab interface."""
from pathlib import Path
import json, math
ROOT=Path(__file__).resolve().parent.parent
DATA=json.loads((ROOT/'physics/tables.json').read_text())
MODAL=json.loads((ROOT/'physics/patch.json').read_text())
PATCH=MODAL['(1, 1)']
S=10**6
NOISE={40:10000,45:5624,50:3163,55:1779,60:1000}
def iq_ok(p):return type(p)==tuple and len(p)==2 and all(type(x)==int and abs(x)<=2*S for x in p)
def inside(p,b,e):return (p[0]-b[0])**2+(p[1]-b[1])**2<=(b[2]+e)**2
def full(n,left,right,thickness_nm=None,slow_ppm=None,*,db=40,qualified=False,closed=False):
    """left and right are IQ tuples in millionths of incident amplitude.
    slow_ppm is real V(Cu)/V(Al) scaled by a million in the Cu-side air drive.
    If closed is False no positive verdict is returned. Flags are external duties.
    """
    if (qualified is not True or type(closed)!=bool or type(db)!=int or db not in NOISE
        or type(n)!=int or n not in (3,4) or not iq_ok(left) or not iq_ok(right)):
        return 'INVALID',()
    if thickness_nm is not None and (type(thickness_nm)!=int or not 0<thickness_nm<2000000):
        return 'INVALID',()
    if slow_ppm is not None and (type(slow_ppm)!=int or abs(slow_ppm)>5000000):
        return 'INVALID',()
    e=38500+NOISE[db]
    table=DATA[str(n)]
    matches=[]
    for m,(x,y) in enumerate(table['high']):
        if not inside(left,x,e) or not inside(right,y,e):continue
        lo,hi=table['count'][m]
        if thickness_nm is not None and not lo<=thickness_nm<=hi:continue
        if n==4 and slow_ppm is not None:
            # 0.090 allowance combines ratio reading, rounding and model residual.
            if m==11 and not -2567000<=slow_ppm<=-1362000:continue
            if m==13 and not -1300000<=slow_ppm<=-470000:continue
        matches.append(m)
    if not matches:return 'OUTSIDE',()
    if not closed:return 'COMPATIBLE_ONLY',()
    return ('UNIQUE' if len(matches)==1 else 'AMBIGUOUS'),tuple(matches)
def layer_ids(mask):return tuple(i+1 for i in range(4) if mask&(1<<i))
def upnorm(p):
    v=p[0]**2+p[1]**2
    s=math.isqrt(v)
    return s+(s*s!=v)
def match_patch(pair,tab,e):
    (x,y),(X,Y)=pair
    (a,b,u),(c,d,v)=tab
    delta=(a*x-b*y-c*X+d*Y,a*y+b*x-c*Y-d*X)
    limit=(u*upnorm((x,y))+v*upnorm((X,Y))
            +(upnorm((a,b))+upnorm((c,d))+u+v)*e)
    return delta[0]*delta[0]+delta[1]*delta[1] <= limit**2
def patch(pairs,*,mode='11',db=40,qualified=False,closed=False):
    """One or two shots with a qualified (1,1) or (2,0) output pair on each. Index zero permits no defect."""
    if (qualified is not True or type(closed)!=bool or type(db)!=int or db not in NOISE
        or type(pairs)!=tuple or len(pairs) not in (1,2)
        or any(type(p)!=tuple or len(p)!=2 or not all(map(iq_ok,p)) for p in pairs)):
        return 'INVALID',()
    if type(mode)!=str or mode not in ('11','20'):return 'INVALID',()
    table=PATCH if mode=='11' else MODAL['(2, 0)']
    e=5000+NOISE[db]
    match=[0] if all(upnorm(z)<=e for p in pairs for z in p) else []
    match += [1<<j for j,tab in enumerate(table) if all(match_patch(p,tab,e) for p in pairs)]
    if not match:return 'OUTSIDE',()
    if not closed:return 'COMPATIBLE_ONLY',()
    return ('UNIQUE' if len(match)==1 else 'AMBIGUOUS'),tuple(match)


def combined(thickness_nm, *, mean=None, slow_ppm=None, pairs=None, mode='11', db=40,
             gauge_ok=False, mean_ok=False, slow_ok=False, mode_ok=False, closed=False):
    """Four leaves, union of full-gap family and one zero-thickness patch plane.
    Qualified flags require independently verified bounds. 'closed' means this
    entire union has been established externally as an exhaustive specification.
    """
    if (gauge_ok is not True or type(thickness_nm)!=int or not 0<thickness_nm<2000000
            or type(db)!=int or db not in NOISE or type(closed)!=bool):return 'INVALID',()
    ks={m.bit_count() for m,(lo,hi) in enumerate(DATA['4']['count']) if lo<=thickness_nm<=hi}
    if not ks:return 'OUTSIDE',()
    if len(ks)!=1:return 'AMBIGUOUS',()
    if ks=={0}:
        if pairs is None:return 'NEED_MODE',()
        st,ids=patch(pairs,mode=mode,db=db,qualified=mode_ok,closed=closed)
        return st,tuple(('patch' if i else 'none',i) for i in ids)
    if type(mean)!=tuple or len(mean)!=2:return 'NEED_MEAN',()
    if slow_ppm is not None and slow_ok is not True:return 'INVALID',()
    st,ids=full(4,*mean,thickness_nm,slow_ppm,db=db,qualified=mean_ok,closed=closed)
    return st,tuple(('gap',i) for i in ids)
