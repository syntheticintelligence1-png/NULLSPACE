"""Exact rational checks for value and derivative cancellation in a cluster."""

from fractions import Fraction as Q
from math import prod
from sys import version_info


def weights(nodes):
    """Return value and derivative weights with top moment one."""
    x = tuple(map(Q, nodes))
    if len(x) < 2 or len(set(x)) != len(x):
        raise ValueError("Choose at least two distinct nodes")
    w, v = [], []
    for a in x:
        inverse_gaps = tuple(1 / (a - b) for b in x if a != b)
        v.append(prod(inverse_gaps) ** 2)
        w.append(-2 * v[-1] * sum(inverse_gaps))
    return tuple(w), tuple(v)


def moments(nodes, w, v):
    """Evaluate degrees zero through 2K-1, including the constant at node zero."""
    x = tuple(map(Q, nodes))
    if len(x) != len(w) or len(x) != len(v):
        raise ValueError("One weight pair per node is required")
    yield sum(w)
    for n in range(1, 2 * len(x)):
        yield sum((w[j] * a + n * v[j]) * a ** (n - 1) for j, a in enumerate(x))


def check(nodes, scale):
    x = tuple(map(Q, nodes))
    k = len(x)
    w, v = weights(x)
    if not any(w):
        raise ArithmeticError("All value weights vanished")
    target = (Q(0),) * (2 * k - 1) + (Q(1),)
    if tuple(moments(x, w, v)) != target:
        raise ArithmeticError(f"Confluent moment mismatch at K={k}")
    # A shift of all nodes does not affect the top surviving moment.
    y = tuple(Q(2, 7) + scale * a for a in x)
    tv = tuple(scale * b for b in v)
    if tuple(moments(y, w, tv)) != target[:-1] + (scale ** (2*k-1),):
        raise ArithmeticError(f"Scaled moment mismatch at K={k}")
    return w, v


def main():
    print("Python", ".".join(str(n) for n in version_info[:3]))
    print("Exact rational computations with fractions.Fraction")
    print("Scaled nodes y = 2/7 + t x, with weights (w,t v)")
    for k in range(2, 33):
        w, v = check(range(k), Q(1, 11))
        if k <= 4:
            print(f"K={k} integer nodes")
            print("  w =", ", ".join(map(str, w)))
            print("  v =", ", ".join(map(str, v)))
            print("  moments =", ", ".join(map(str, moments(range(k), w, v))))
        # A second, nonuniform family, with a reversed orientation on rescaling.
        check([Q(2*j-1, j+3) for j in range(k)], Q(-3, 17))
    print("PASS for every K from 2 through 32 on both node families")
    print("All moments below 2K-1 vanish and degree 2K-1 gives 1 or t^(2K-1)")


if __name__ == "__main__":
    main()
