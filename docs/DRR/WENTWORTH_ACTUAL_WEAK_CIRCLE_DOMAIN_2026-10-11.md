# Actual weak circle domain for Wentworth's disk multiplier

Source: Wentworth (2008), §3, Remark 3.2 and Lemma 3.3, pp.343–344, https://www.math.umd.edu/~raw/papers/bose.pdf. This supplies the genuine first weak-derivative interpretation of the maximal circle multiplier used in the checked smooth disk DtN identity.

## Geometric conventions

The angle quotient is R/(2πZ). The boundary Hilbert space is complex L² for probability Haar measure dθ/(2π), and the Fourier index is all integers. The existing measure identity identifies arclength at radius ε with 2πε times this Haar measure. All first derivatives in this milestone are derivatives of actual functions of the real angular variable.

`WeakAngularDerivative f g` is defined by genuine integration by parts against every complex-valued, C¹, 2π-periodic function φ:

    inner(trace(φ), g) = -inner(trace(φ′), f).

The pairing is the actual L² Hermitian pairing, conjugate-linear in the first slot. The actual normalized integral identity is proved for continuous traces and also for a continuous test paired against an arbitrary L² class. The weak relation is explicitly identified with the literal Haar integral integration-by-parts equation. No Fourier coefficient equation is a premise of this definition.

## Proved construction

1. Continuous complex periodic functions descend to the actual circle and define genuine L² classes. Actual C¹ differentiation gives the coefficient equation `coeff(φ′,n) = i*n*coeff(φ,n)`. The constant coefficient vanishes by the fundamental theorem of calculus and the periodic seam, separately from the nonzero-frequency integration-by-parts proof.
2. Every signed Fourier mode is an actual C¹ periodic test with its actual derivative. Testing the weak identity against these functions derives the signed coefficient equation for the weak derivative. Conversely, Parseval and the actual derivative coefficient theorem prove the full weak identity for all C¹ periodic tests.
3. For every f in boundary L², membership in the maximal |V| domain is equivalent to existence of such a weak derivative. The derivative is constructed by inverse Fourier transform only after weighted square summability is established. It is unique, has zero average, and its norm equals the norm of |V|f.
4. For an original globally C² real Cartesian field harmonic on the full round disk of radius ε=exp(b), the actual value trace has a weak angular derivative whose norm is ε times the actual outward normal trace norm. Division by ε gives a weak tangential derivative with exactly the normal trace's L² norm.

The input value is not required to have zero mean. The derivative's zero mode is a conclusion. Radius factors and outward disk orientation match the earlier actual smooth disk DtN theorem.

## Scope and remaining work

This is a genuine weak first-derivative domain characterization, not an abstract assumption identifying a supplied Sobolev space. It does not yet construct a weak harmonic extension for arbitrary boundary H¹ data or prove a global compact-cap Green theorem. The actual disk normal theorem still has the explicit stronger hypothesis of a globally C² real field harmonic on the round disk. The compact exterior geometry, its harmonic continuation, and the bosonization determinant coefficient remain further work.

## Focused verification

The accompanying receipt records exact successful local source checks, source and artifact hashes, the unchanged project dependency closure, and direct axiom reports. Nine additive Lean files, including two direct audits, cover twenty-two endpoints, with only propext, Classical.choice and Quot.sound. Checks use the pinned Lean 4.28.0 / Mathlib 8f9d9cff runtime, one compiler process, 6500 MB and 180 seconds per source at default heartbeats. Accepted inputs are reused; no whole-repository build or hosted CI is claimed.
