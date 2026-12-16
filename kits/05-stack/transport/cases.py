"""Independent material specification and finite-aperture forward controls.
A positive applied pressure travels from the first Cu face toward the last Al.
"""
from acoustic import Medium, W
import numpy as np

# name, um, kg/m3, m/s, loss center, loss halfwidth
MATERIALS=[
    ("Cu", 11.7,8940.,4660.,.0005,.0005),
    ("anode",85.2,1579.,1625.,.035,.01),
    ("separator",12.,696.,1605.,.035,.01),
    ("cathode",75.6,2928.,1447.,.035,.01),
    ("air",40.,1.2,343.,.002,.001),
    ("Al",16.3,2700.,6250.,.0005,.0005),
    ("PET",25.,1400.,2300.,.015,.005)
]

def factors(variant):
    """One immutable material draw per variant, four independent factors per layer."""
    if variant==0: return np.zeros((4,7,4))
    if variant in (1,2): return np.full((4,7,4),(-1. if variant==1 else 1.))
    if variant in (3,4):
        ix,iy=np.indices((4,7))
        # foil vs porous and interleaf contrasts, with opposite speed and thickness
        j=np.where((iy==0)|(iy==5),1.,-1.)
        q=2*(ix%2)-1.
        return (1 if variant==3 else -1)*np.stack([q,j,-q,-j],axis=2)
    g=np.random.default_rng(885121+variant)
    if variant<9: return g.choice([-1.,1.],size=(4,7,4))
    return g.uniform(-1.,1.,(4,7,4))

def specimen(mask,variant,scenario='facial',leaves=4):
    assert leaves in (3,4) and 0<=mask<2**leaves
    assert scenario in ('facial','twin','aperture','perimeter')
    if scenario=='twin': assert mask in (1,2,4,8)
    delta=factors(variant)
    stack=[];split=None
    for j in range(leaves):
        for k,(name,um,rho,c,eta,etamax) in enumerate(MATERIALS):
            if name=='PET' and j==leaves-1:continue
            if name=='air':
                if not(mask&(1<<j)):continue
                if scenario=='twin':
                    split=len(stack)
                    continue
            dx,dz,ds,dl=delta[j,k]
            thick=um*(1+dx*(.05 if name=='air' else .01))
            C=c/(1+.01*ds)
            Z=rho*c*(1+.05*dz)
            stack.append(Medium(name,thick*1e-6,Z/C,C,eta+etamax*dl))
    return stack,split

def occlusion(n):
    """Opposite 2x2 mm corners as in twin8 of the electrical experiment."""
    assert n%5==0
    q=n//5
    i,j=np.indices((n,n))
    flag=((i<q)&(j<q))|((i>=4*q)&(j>=4*q))
    assert np.count_nonzero(flag)*25==n*n*2
    return flag

def profile(n,orientation,role,variant,scenario='facial'):
    """Complex normalized incident pressure or receiving weight.
    Orientation 0 = from Cu. Role 0 = transmit, 1 = receive.
    """
    X,Y=(np.indices((n,n))+.5)/n
    if orientation: X,Y=Y,1-X
    if (variant//2)%2:X=1-X
    if variant%2:Y=1-Y
    if scenario=='aperture':
        # Deliberately underfilled probe. Approximately 1/4 of the face is illuminated.
        a=((X-.48)**2+(Y-.52)**2<.28**2)
        v=a*np.exp(1j*2*Y)
    else:
        # Use matched and opposite amplitude and phase tapers, and exact strip omissions.
        u=1-2*role
        if n%64==0 and variant%3==1:
            mask=(X>1/64) if not role or variant%2 else (Y<63/64)
            v=mask*(1+.075*u*np.cos(np.pi*X)+.05j*np.cos(3*np.pi*Y))
        else:
            v=1+.168*(u if variant%2 else 1)*np.cos(np.pi*X)+.12j*u*np.cos(2*np.pi*Y)
    v=v/np.mean(v)
    rms=np.sqrt(np.mean(abs(v-1)**2))
    assert abs(np.mean(v)-1)<2e-14
    assert (rms<=.15)==(scenario!='aperture')
    return v

