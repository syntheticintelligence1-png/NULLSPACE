#!/usr/bin/env python3
"""Compare every C++ modular result at small n with direct rational solutions.

Run beside verify.cpp with Python 3.10+, SymPy and a C++17 compiler.
The temporary copy of the checker differs solely by a pre-sort print
statement. Exact counts and the accepted prime are checked as well.
"""

import csv
from fractions import Fraction
import io
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import sympy as sp
from sympy.polys.matrices import DomainMatrix


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def inverse_laplacian(n, omitted=None):
    """Construct the matrix directly from all pairs at Manhattan distance 1."""
    nodes = [(x, y) for y in range(n) for x in range(n)]
    edges = []
    lap = sp.zeros(n*n)
    for i, (x, y) in enumerate(nodes):
        for j, (u, v) in enumerate(nodes[:i]):
            if abs(x-u)+abs(y-v) == 1 and (j, i) != omitted:
                edges.append((j, i))
                lap[i, i] += 1
                lap[j, j] += 1
                lap[i, j] -= 1
                lap[j, i] -= 1
    # Ground the last vertex. inv_den works over the integers and returns
    # a common denominator for the complete rational inverse.
    num, den = DomainMatrix.from_Matrix(lap[:-1, :-1]).inv_den()
    inverse = sp.zeros(n*n)
    inverse[:-1, :-1] = num.to_Matrix()
    return sorted(edges), inverse, int(den)


def readings(inverse, den, pairs):
    return tuple(Fraction(int(inverse[i,i]+inverse[j,j]-2*inverse[i,j]), den)
                 for i,j in pairs)


def check(n, prime, items):
    require(sp.isprime(prime) and (prime-1) % (2*n) == 0, f'bad prime at n={n}')
    edges, q, den = inverse_laplacian(n)
    require(len(edges) == len(items) == 2*n*(n-1), f'edge count at n={n}')
    pairs = [(0, n-1), (n*n-n, n*n-1), (0, n*n-n+1)]
    intact = readings(q, den, pairs)
    distinct = set()
    for (a, b), row in zip(edges, items):
        require(row[:4] == [n, prime, a, b], f'index error at n={n}, edge={(a,b)}')
        # Independently invert the grounded intact matrix. Use the exact
        # rank-one formula to get the three rational changes.
        denom = int(den*(den-q[a,a]-q[b,b]+2*q[a,b]))
        require(denom != 0 and denom % prime != 0, f'bad denominator at n={n}')
        vals = tuple(Fraction(int(q[a,i]-q[a,j]-q[b,i]+q[b,j])**2, denom)
                     for i, j in pairs)
        if n <= 6:
            # Also solve the altered matrix itself. This comparison uses
            # no edge-update identity and no reflection formula.
            _, alt, alt_den = inverse_laplacian(n, omitted=(a,b))
            trial = tuple(x-y for x,y in zip(readings(alt,alt_den,pairs),intact))
            require(trial == vals, f'direct outage mismatch at n={n}, edge={(a,b)}')
        residues = [v.numerator * pow(v.denominator, -1, prime) % prime for v in vals]
        require(residues == row[4:], f'modular mismatch at n={n}, edge={(a,b)}')
        distinct.add(vals)
    require(len(distinct) == len(edges), f'rational collision at n={n}')
    return len(edges)


def main():
    cpp = Path(__file__).resolve().with_name('verify.cpp').read_text(encoding='utf-8')
    mark = 'sig.push_back(t);'
    require(cpp.count(mark) == 1, 'cannot identify the signature insertion')
    cpp = cpp.replace(mark, '''
    cerr << n << ',' << P << ',' << a << ',' << b << ','
         << t[0] << ',' << t[1] << ',' << t[2] << endl;
    ''' + mark)
    with TemporaryDirectory() as td:
        src = Path(td, 'signatures.cpp')
        exe = Path(td, 'signatures.exe' if os.name == 'nt' else 'signatures')
        src.write_text(cpp, encoding='utf-8')
        subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++17', '-O2',
                        str(src), '-o', str(exe)], check=True)
        print('n,prime,exact_distinct,modular_coordinates_matched,direct_outages_matched')
        total = direct = 0
        for n in range(3, 13):
            run = subprocess.run([str(exe), str(n), str(n)], text=True,
                                 capture_output=True, check=True)
            accepted, = csv.DictReader(io.StringIO(run.stdout))
            prime = int(accepted['prime'])
            require(int(accepted['n']) == n, 'wrong checker size')
            rows = [list(map(int, r)) for r in csv.reader(io.StringIO(run.stderr))]
            # Disregard failed prime attempts. At each n the accepted
            # prime must have exactly one item for every edge.
            count = check(n, prime, [r for r in rows if r[1] == prime])
            require(count == int(accepted['verified_distinct']), 'wrong checker count')
            outages = count if n <= 6 else 0
            print(f'{n},{prime},{count},{3*count},{outages}')
            total += count
            direct += outages
        require((total, direct) == (1140, 136), 'unexpected totals')


if __name__ == '__main__':
    main()
