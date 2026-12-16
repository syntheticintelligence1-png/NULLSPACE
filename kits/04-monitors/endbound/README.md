# Kelvin access with two uncertain patches on each end

Run `python -B verify.py` with ordinary unoptimized Python and NumPy. The geometric enclosure uses rational arithmetic, checked integer operations and analytic interpolation errors. No sampled patch shape or forward solution supplies a bound. See check.log for the computed support tests. These are external calculations. The derivation below uses the passive transfer inequality in the paper.

## Result

The cross section is the unit square. The axial coordinate runs between two planar ends at least 2 units apart. Its first and last unit depths are caps. The real positive isotropic bulk resistivity is an arbitrary bounded, uniformly positive function of axial position alone. In both caps it lies in [0.95/k,1.05/k]. Let R be the integral of the actual resistivity over the whole length, including both caps. In physical units multiply all resistances by reference resistivity divided by side length.

Each end has a force electrode on an arbitrary measurable subset of [0,3/8] × [0,1] and a sense electrode on a subset of [5/8,1] × [0,1]. Each subset must have area at least 3/32. Use a constant specific contact impedance on each actual subset with nonnegative real part. Include zero as the perfectly conducting shunt condition. The rest of the boundary is insulated. Assume well-posed static CEM solutions and successful current delivery. Impedances and footprints may change between readings. Reciprocity uses one frozen state at a time.

For unit force current and zero sense loading, T denotes the sense difference with the same sign convention. The complex error T−R lies in the closed disk with real diameter

$$
[-2.646/k,\ 1.240/k].
$$

Equivalently the center is −0.703/k and the radius is 1.943/k. The diameter length is 3.886/k, including the 5% cap resistivity variation. This is a sufficient enclosure. The physical extrema may be tighter. A separate bound on the diagonal response after removing the explicit series contacts is |Zᵦ−R| ≤ 6.496/k for either electrode pair. For the diagonal add the two direct terms zₑ/areaₑ when reconstructing the terminal response.

## Polarization

Let i and q inject and withdraw one unit on the force and sense pair respectively. From the terminal matrix subtract the diagonal series contacts to get the body bilinear form B. Reciprocity follows by subtracting the two weak equations with interchanged test functions, using a bilinear pairing. The complex tensor here is a real scalar and the boundary coefficients commute with transposition. Thus for d=(i+q)/2 and t=(i−q)/2,

$$
T=B(q,i)=B(d,d)-B(t,t).
$$

The fictitious simultaneous drives d and t are algebraic identities at the same contact configuration. They require no separate measurements. For each one the transfer inequality places B(v,v) in the disk with diameter [Lᵥ,Uᵥ]. The lower trial uses any potential constant on every patch. The upper trial uses any equilibrated current field with each patch's outward current density uniform. On the diagonal, L is twice the applied current functional minus trial potential energy, and U is trial flux energy. Increasing U or decreasing L preserves containment.

For d, the basic trial potential with constant cross-sectional value and unit longitudinal current gives L=R. For t, there is no net longitudinal current. Each cap independently gives at least 0.32×0.95/k by the calculation below. The verified upper trials give U_d ≤ R+2×0.88×1.05/k and U_t ≤ 2×1.26×1.05/k. Taking the difference of the two complex disks gives the stated diameter. No nesting across different pairs of cap resistivities is required.

## Lower trial for the opposing drive

On the unit end face prescribe p(x)=1 up to 3/8, then interpolate linearly to −1 at 5/8 and keep that value thereafter. Extend harmonically through the cap to zero at depth 1, with insulated sides. The opposite end uses the negative extension. This trace is constant on every permissible electrode, and its pairing with the local half-opposing currents equals one. The normalized energy for unit conductivity is

$$
E=\tfrac12\sum_{n\ge1} a_n^2 n\pi\coth(n\pi),
\qquad
a_n=\frac{16[\cos(3n\pi/8)-\cos(5n\pi/8)]}{(n\pi)^2}.
$$

This follows by integration by parts and separation of variables. The mean trace vanishes. Summing through 23 and bounding the remaining energy by 512×1.004/(2π³×23²) gives E < 25/8. The cap conductivity is at most k/0.95. Optimizing the trial potential amplitude gives at least 0.95/(kE) per cap.

## Upper trial from a boundary moment calculation

Let f and g be the two normalized patch indicator densities on one cap. Each integrates to one and lies in [0,32/3]. The boundary deviations h_d=(f+g)/2−1 and h_t=(f−g)/2 have zero mean. Disjointness gives squared L² norms at most 13/3 and 16/3, respectively. Add the harmonic Neumann correction of each h to the constant axial field for that drive, taking zero normal component on the other five faces of the cap. The outward sign reverses at the other end. The corrections have zero cross-sectional mean axial component at every depth. They therefore have zero energy cross term with the longitudinal field even when resistivity varies axially.

The correction for a mode of transverse frequency r=√(p²+q²)>0 has the depth profile cosh(πr(1−z))/(πr sinh(πr)) times its end density coefficient. Its gradient gives a feasible flux field. The unweighted correction energy is

$$
\sum_{p,q\ge0,\ r>0}
\lambda(r)b_{pq}m_{pq}^2,
\qquad
\lambda(r)=\frac{\coth(\pi r)}{\pi r},
\quad b_{pq}=(1+[p>0])(1+[q>0]),
$$

where m is the integral of h times cos(pπx)cos(qπy). The physical energy is at most 1.05/k times this sum. For a single drive pair the bound λ(1)<0.32 and squared deviation at most 29/3 give 2×0.32×(29/3)×1.05/k=6.496/k.

For the two polarities retain the eight nonconstant modes with r<3. Round λ(3) and each retained λ(r) up to a multiple of 10⁻⁶. By Parseval the sum is at most the rounded tail coefficient times the squared L² bound, plus the weighted eight moment squares with coefficients b times the differences of the rounded mode and tail coefficients. Here are the remaining steps used by verify.py.

1. An arbitrary linear combination of the eight moments is an integral on each stripe. Reflect the right stripe to the left, changing each cosine by (−1)ᵖ and changing its sign again for t. The nonconstant modes integrate to zero against the subtracted uniform field. Each stripe contributes one half of a normalized average.
2. Interpolate each cosine product bilinearly on a 64 × 64 grid of the unit face. The uniform error is at most 10(p²+q²)/(8×64²) by applying the linear interpolation error along each coordinate. The vertex value enclosure adds 2×10⁻⁶. The integrated bilinear basis functions under density at most 32/3 give mass caps equal to (32/3)/(4×64²) times 1, 2 or 4 according to whether a stripe vertex is a corner, edge or interior vertex. Total mass is one. Repeat vertices with those multiplicities. The largest possible relaxed weighted average is the mean of the largest quarter of the repeated entries. Add the absolute coefficient weighted interpolation errors. This support bound works for arbitrary measurable patches, including disconnected ones.
3. Apply those linear bounds in both signs to enclose each moment. Reflecting y permits m₀₁ ≥ 0. In the common case reflecting x and exchanging the patches independently permits m₁₀ ≥ 0. Both transformations preserve the squared energy. On each box [l,u], replace m² by its secant upper bound (l+u)m−lu. Use the support calculation on the resulting linear combination. Bisect a coordinate whenever the bound exceeds the target. Children include the midpoint. The checker exhausts all boxes below the stated bounds.
4. The checker brackets π by the alternating arctangent series in Machin's identity. A finite positive series lower bounds the exponential in coth. The degree-22 cosine polynomial is evaluated after reduction to [0,π], including an explicit Taylor remainder and error from π. Products and partial sums using fixed-width integers are bounded before evaluation. Sorted top sums and rational comparisons use Python arbitrary-precision integers. Printed decimals are for inspection only.
