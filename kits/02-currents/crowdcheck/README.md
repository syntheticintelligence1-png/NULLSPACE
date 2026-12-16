# Exact verification of the crowding witness

For $K\ge 2$ distinct real nodes $x_j$, consider

$$
    L(f) = \sum_j \left(w_j f(x_j) + v_j f'(x_j)\right).
$$

The module `Confluent.lean` proves the following statements over the reals.

* `Crowding.moments_injective` proves that values of $L$ on the first $2K$ monomials determine all the weights.
* `Crowding.sharp_witness` gives weights with at least one nonzero $w_j$, vanishing moments through degree $2K-2$, and response 1 at degree $2K-1$.
* `Crowding.integer_nodes` specializes this to $x_j=j$ for $0\le j<K$.
* `Crowding.scale_sample` proves the degree-$n$ moment scales by $t^n$ under $(x,w,v)\mapsto (tx,w,tv)$.
* `Crowding.polynomial_zero` extends vanishing monomial tests to arbitrary coefficient lists of the corresponding length.
* `Crowding.residual_bound` shows that if values and derivatives differ from those of a canceled polynomial by at most $r$ at each node, the absolute response is at most $r\sum_j(|w_j|+|v_j|)$.

In the paper the nodes are integers and the center spacing is $2\eta$. A Taylor estimate for the dipole kernel supplies $r = O(\eta^{2K-1})$ at these nodes. The proof there rescales the weights to $\max_j |w_j|=1$, which preserves the vanished moments. The formal verification covers the finite algebraic steps above. The analytic estimates for Taylor remainders, inclusion interactions, uniform sampling, and finite electrodes remain paper proofs.

## Explicit rational examples

For $P(z)=\prod_j(z-x_j)^2$, the explicit weights are

$$
 v_j = \prod_{i\ne j}(x_j-x_i)^{-2},\qquad
 w_j = -2v_j\sum_{i\ne j}\frac{1}{x_j-x_i}.
$$

To derive the formula, take the constant and linear coefficients of $(z-x_j)^2/P(z)$ expanded at $x_j$. They give the coefficients of the double and simple poles in $1/P(z)$. Subtracting the associated partial fractions removes every pole and leaves a polynomial vanishing at infinity. Thus
$$
 \frac{1}{P(z)} = \sum_j
 \left(\frac{v_j}{(z-x_j)^2}+\frac{w_j}{z-x_j}\right).
$$
The coefficient of $z^{-n-1}$ on the right is $L(X^n)$. The left side begins at $z^{-2K}$ with coefficient 1. The leftmost node has nonzero $w_j$.

The Python program `witness.py` directly evaluates this formula with rational arithmetic on two node families for every $K=2,\dots,32$, including shifted and rescaled examples. The Lean proof obtains the general result through linear algebra and elimination of nodes by successive factors $X-x_i$. Verification of the displayed closed form itself is by the partial-fraction argument and the finite rational checks.

## Reproduce

With Python 3.10 or later, Lean 4.19.0, and mathlib v4.19.0 available in the Lean search path, run

```sh
python3 check.py
```

For a separate checkout using Lean's package manager and the provided version pins, run

```sh
lake update
lake exe cache get
lake env python3 check.py
```

Only the Python standard library is needed for `python3 witness.py`. The combined run in `check.log` compiled the Lean source, reimported the resulting module, checked dependencies of the six listed theorems and ran the rational checks. These checks allow only the standard axioms of propositional extensionality, classical choice, and quotient soundness.
