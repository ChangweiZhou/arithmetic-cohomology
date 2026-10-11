# Geometric harmonic disk modes and their full circle graph core

This builds on the actual complex circle L² multiplier checkpoint f24d243a58ca9a2b9d28bb4b5c8e77e6e7814382. Its source target is Wentworth (2008), §3, Remark 3.2 on p.343: εP_B(ε)=|V|, where the disk normal points in the increasing radial direction. Primary source: https://www.math.umd.edu/~raw/papers/bose.pdf.

## What is actually constructed

For every integer n and radius ε, `diskMode n ε z` is the explicit Euclidean harmonic polynomial:

- n ≥ 0: (z/ε)^n
- n < 0: the complex conjugate of (z/ε)^|n|

`diskMode_harmonic` proves `InnerProductSpace.HarmonicAt` for this actual function on the complex plane. Harmonicity is not a premise. The polynomial construction includes the constant mode and both signed orientations.

For ε ≠ 0, `diskMode_boundary` proves that its trace on z=ε exp(iθ) equals exp(inθ). `diskMode_outward_derivative` computes the actual real derivative with respect to radius, giving (|n|/ε)exp(inθ). The geometric interpretation uses positive ε. This is the outward normal of the disk; it must not be substituted for the opposite normal of its complement.

`diskNormalMap` is defined from that derivative, and `diskNormalTrace` is its genuine circle L² class. The theorem `diskNormalTrace_scaled` identifies ε times this constructed normal trace with the previously constructed maximal |V| operator on the corresponding boundary mode. The operator eigenvalue is therefore established by differentiating a harmonic function, rather than being assigned to a proposed DtN map.

## Beyond isolated modes

`hasSum_disk_normal_graph` proves joint L²×L² convergence for every f in the maximal |V| domain:

- Fourier sums of a_n exp(inθ) converge to f
- Fourier sums of a_n times the actual scaled disk normal traces converge to |V|f

The finite-sum net retains all integer frequencies. Together with the preceding closed-graph theorem, this is a concrete Fourier core realization of the entire maximal multiplier graph. The second coordinate is built from actual geometric normal derivatives. No additional regularity, positivity or coefficient identity is assumed for this result beyond membership in the explicitly defined maximal domain and ε ≠ 0.

## Normalizations

`fourier_angle` proves the exponent is exactly inθ because the angular period is 2π. Probability Haar is dθ/(2π); the preceding checkpoint proves the conversion to angular volume and arc length. `arcLength_univ` additionally proves that the radius-ε circle has length 2πε for ε ≥ 0. These factors remain explicit for future determinant/length comparisons.

## Verification and remaining scope

The accompanying focused local receipt binds the three new sources, their unchanged imported circle producers, raw direct-check logs and the ten-endpoint standard-only axiom audit. Lean 4.28.0 and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365 match the branch pins. No hosted CI or whole-repository build is claimed.

This does not yet give a full Sobolev boundary-value/uniqueness theorem for arbitrary harmonic functions on the disk. It does not construct the exterior DtN or harmonic continuation on a punctured compact surface, discharge the mixed-Q Green hypotheses, prove a full-circle trace-ideal estimate, or evaluate a zeta determinant. Wentworth's Proposition 3.5, the numerical jump determinant/length limit 1/2, bosonization and global arithmetic DRR remain open.
