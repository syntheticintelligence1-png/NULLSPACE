"""Exhaustive floating-point comparison of normalized 21-drive templates.

Run python3 directions.py next to decode.py and verify.py.
This checks the directions of the noiseless theoretical signals for
all edge pairs. It does not certify a lower bound on the voltage gap.
"""
from decode import design, measurement_design, templates, display
import numpy as np


def closest_directions(vectors, block=384):
    """Inspect each unordered pair. Recheck each block's leading ties directly."""
    count = 0
    best = np.inf
    witness = None
    N = len(vectors)
    for i in range(0, N, block):
        A = vectors[i:i+block]
        for j in range(0, i+1, block):
            B = vectors[j:j+block]
            dot = A @ B.T
            if i == j:
                dot[np.triu_indices(len(A))] = -np.inf
                count += len(A)*(len(A)-1)//2
            else:
                count += len(A)*len(B)
            if not np.isfinite(dot.max()):
                continue
            # ||a-b||^2 = 2-2<a,b> for unit vectors. Compare the actual
            # differences for every near tie to avoid subtractive cancellation.
            r, s = np.where(dot >= dot.max()-1e-12)
            chord = np.linalg.norm(A[r]-B[s], axis=1)
            k = np.argmin(chord)
            if chord[k] < best:
                best = chord[k]
                witness = (i+r[k], j+s[k])
    assert count == N*(N-1)//2
    r, s = witness
    direct = np.linalg.norm(vectors[r]-vectors[s])
    assert direct > 0 and abs(direct-best) < 1e-12
    assert abs(direct**2 - (2 - 2*np.dot(vectors[r], vectors[s]))) < 1e-12
    return count, direct, (r, s)


if __name__ == "__main__":
    triples = design()
    print("All unordered pairs of unit template directions, same 21-drive design.")
    print("Floating-point check, with direct subtraction for near ties.")
    print("Symmetry can give multiple witnesses for a minimum.")
    print(" n   edges   pairs tested    minimum chord      one witness (x,y,z,axis)")
    for n in (15, 16):
        _, _, project = measurement_design(n, triples)
        labels, directions, _ = templates(n, triples, project)
        count, chord, (i, j) = closest_directions(directions)
        print("%2d   %5d    %9d      %.10e     %s    %s" %
              (n, len(labels), count, chord, display(labels[i]), display(labels[j])))
