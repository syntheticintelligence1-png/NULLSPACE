"""Exact rational material acceptance and isolated-pillar substrate calculations.
Run with python3 budgets.py. No packages required.
"""
from fractions import Fraction as Q
import itertools

def cuts():
    # name, nominal slot length mm, stock rho, design rho, assigned bond fractions
    grades = [('cap',2,Q(1,58),Q(1,58),0),
              ('spacer',10,Q('0.15'),Q('0.15'),Q(3,2)),
              ('normal',8,Q('0.15'),Q('0.15'),1),
              ('A',8,Q('0.60'),Q('0.60'),1),
              ('B',8,Q('1.04'),Q('1.05'),1)]
    print('Fabrication gates. Raw length (mm), target, low, high (microohms), low/high errors (%)')
    for label,l,r,c,k in grades:
        # Overall widths in mm. Rho in ohm mm2/m. Each full joint at most 2 microohms.
        l0=l-Q('0.031')*k
        nominal=1000*l*c/4
        lo=1000*(l0-Q('.010'))*r*Q('.98')/Q('2.005')**2
        hi=1000*(l0+Q('.010'))*r*Q('1.02')/Q('1.995')**2 + 2*k
        assert Q('.95')*nominal < lo <= hi < Q('1.05')*nominal
        print('%7s %7.4f %10.5f %10.5f %10.5f %8.4f %8.4f' %
              (label,l0,nominal,lo,hi,100*(lo/nominal-1),100*(hi/nominal-1)))
        if k:
            # Four interior joints, at most 8% missing through-section each.
            # One 1 mm correction collar in a spacer, two in an internal piece.
            n=1 if k==Q(3,2) else 2
            inflation=Q(8,92)
            leq=Q(1,3)+Q("2.005")**2/9
            extra=inflation*n*(1+1000*r*Q('1.02')*leq/Q('1.995')**2)
            # Every piece pays half the 2 microohm seam bound on each interior face.
            assert Q("7.90")/Q("1.995")**2 < 2
            assert (hi+extra)/nominal<Q("1.04706")
            print('  with 8%% internal voids: high %10.5f, error %7.4f%%' %
                  (hi+extra,100*((hi+extra)/nominal-1)))
    assert 2*2+2*Q('9.9535')+3*Q('7.9690')+6*Q('.031') == 48

def ends():
    # Lower bound exp(2*pi*h/b) with strictly positive terms.
    from math import factorial
    h,b,pi = Q('.995'),Q('1.0025'),Q('3.14')
    x=2*pi*h/b
    m=sum(x**i/factorial(i) for i in range(21))
    assert (m+1)/(m-1)<Q('1.005')
    assert b/pi*Q('1.005') < Q('.321')
    assert Q('.321')*Q('1.02')/Q('.9975')**2 < Q('.336')
    # Also allow an absolute minimum 0.375 mm2 per pad on the bench.
    assert Q('.377')>=Q('2.005')**2*Q(3,32)
    for loss,avg,target in [(Q(16,3),1,Q('2.912')),(Q(16,3),0,Q('3.584')),
                            (Q(32,3),1,Q('6.496'))]:
        assert 2*Q('.321')*Q('1.02')*(loss-avg/b**2)<target
    print('Finite cap corrections pass for the stated bench dimensions.')

def cost(a,b,rho):
    # Unit-width prism. rho is W reference resistivity in ohm metres.
    # Upper slope bounds, including the 5 percent process allowance.
    k=rho*(58*10**6)
    x=[(1,1/k),(5,1),(4,4 if a else 1),(4,1),(4,7 if b else 1),(5,1),(1,1/k)]
    M=Q(0)
    area=quad=grad=length=Q(0)
    for h,w in x:
        w=w*Q('1.05')
        area+=h*M+w*h**2/2
        quad+=h*M*M+M*w*h**2+w*w*h**3/3
        grad+=h*w*w
        M+=h*w
        length+=h
    assert length==24
    variance=quad-area*area/length
    # sigma_Si <=100 S/m. Square collar 2a, pitch >=5a.
    return (Q(16,3)*grad+6*variance)*100*rho

def silicon():
    rho=Q(54,10**9)
    print('Silicon collar for single W pillar. P in units of rho_W/a (27 milliohm at 2 um).')
    for a,b in itertools.product(range(2),repeat=2):
        p=cost(a,b,rho)
        assert p<{(0,0):Q('.04130'),(1,0):Q('.12122'),
                  (0,1):Q('.25143'),(1,1):Q('.38621')}[a,b] < Q('.387')
        print('A=%d B=%d P=%.9f  (%.6f milliohm)'%(a,b,p,27*p))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Use ordinary Python with assertions enabled.')
    cuts()
    ends()
    silicon()
