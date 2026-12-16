"""Check AB, DC, AE against every complete break, over a prime field.

Each distinct modular triple proves distinct rational readings, provided all
solves and rank-one divisions succeed. No floating-point arithmetic is used.
"""
from fractions import Fraction
from sys import argv

P = 1000003

def check(n, lam):
    q = lam.numerator * pow(lam.denominator, -1, P) % P
    assert q
    N = n*n
    edges = []
    for a in range(N):
        if a % n != n-1:
            edges.append((a, a+1, 1))
        if a+n < N:
            edges.append((a, a+n, q))
    matrix = [[int(j == i+N) for j in range(2*N)] for i in range(N)]
    for a,b,c in edges:
        matrix[a][a] += c
        matrix[b][b] += c
        matrix[a][b] -= c
        matrix[b][a] -= c
    # Add a unit shunt at A to fix gauge for balanced right-hand sides.
    matrix[0][0] += 1
    for i in range(N):
        k = next(k for k in range(i,N) if matrix[k][i] % P)
        matrix[i],matrix[k] = matrix[k],matrix[i]
        scale = pow(matrix[i][i], -1, P)
        row = matrix[i] = [x*scale%P for x in matrix[i]]
        for j in range(N):
            if j != i and matrix[j][i] % P:
                t = matrix[j][i]
                matrix[j] = [(x-t*y)%P for x,y in zip(matrix[j], row)]
    G = [row[N:] for row in matrix]
    pairs = [(0,n-1),(N-n,N-1),(0,N-n+1)]
    readings = set()
    rays = set()
    for a,b,c in edges:
        d=lambda u:G[a][u]-G[b][u]
        gain=c*pow(1-c*(d(a)-d(b)), -1, P)
        readings.add(tuple((d(u)-d(v))**2*gain%P for u,v in pairs))
        if lam != 1:
            U,V,W=d(0)-d(n-1),d(0)-d(N-1),d(N-n)-d(N-n+1)
            scale=pow(V**2,-1,P)
            rays.add((U**2*scale%P,W**2*scale%P))
    assert len(readings)==len(edges)
    if lam != 1:
        assert len(rays)==len(edges)
    print(f"{n} x {n}, lambda={lam}, {len(readings)} distinct break triples modulo {P}"
          + (f", {len(rays)} distinct unknown-size rays" if rays else ""))
if __name__ == "__main__":
    for n in range(3,8):
        check(n,Fraction(1))
    for n in range(3,12):
        check(n,Fraction(101,100))
    if len(argv)>1:
        check(int(argv[1]), Fraction(argv[2]))
