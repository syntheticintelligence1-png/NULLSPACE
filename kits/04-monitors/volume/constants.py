"""Exact bounds on the constants in obstruction.md. No third-party packages."""
from fractions import Fraction as Q

def constants():
    # Machin identity and alternating-series bounds.
    a=sum((-1)**i*Q(1,(2*i+1)*5**(2*i+1)) for i in range(6))
    pi=Q('3.14159')
    assert 16*a-4*Q(1,239)>pi
    # Positive terms of the exponential series bound exp(+12*pi) from below.
    s=x=Q(1)
    for i in range(1,120):
        x=x*12*pi/i
        s+=x
    alpha=Q('1.05')*(Q(1,3)+1/pi**2)
    C=alpha*Q(32,3)
    D=alpha*2*Q(29,3)
    M=Q(3,2)
    for u,v in [((1,1,1),(Q('1.5'),1,Q('.5'))),((4,1,1),(1,4,1)),((1,1,7),(4,1,4))]:
        assert sum(u)==sum(v)
        assert all((a-b)**2<=M**2*a*b for a,b in zip(u,v))
    assert C<Q('4.869') and D<Q('8.824')
    assert M*C/s < Q('3.10e-16')
    assert M*D/s < Q('5.62e-16')
    assert 63+D<72 and 63+D+2*100*Q(32,3)<2250
    assert M*D/s*(1+Q(72,100000)) < Q('5.63e-16')
    assert (22-D)/(1+Q(2250,100000)) > Q('12.8')
    assert Q('5.63e-16')/(2*Q('12.8')) < Q('2.2e-17')
    print('PASS rational constants in obstruction.md')
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Do not disable assertions')
    constants()
