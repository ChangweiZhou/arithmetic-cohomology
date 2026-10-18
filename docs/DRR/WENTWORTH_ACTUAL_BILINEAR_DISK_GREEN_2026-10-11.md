# Actual bilinear disk Green and harmonic normal-data symmetry

Source: Wentworth (2008), §3, pp.343–344, https://www.math.umd.edu/~raw/papers/bose.pdf. This builds on the genuine complete round-disk Green milestone 4bfeaed5 and supplies the two-field geometric identity needed to test an arbitrary harmonic field against the actual Fourier-mode extensions.

## Original fields and geometric derivation

The inputs u,v are two independent globally C² real-valued functions on the Cartesian plane. Their derivatives are actual real Fréchet derivatives. The mixed energy is ∂x u ∂x v + ∂y u ∂y v. The original mixed flux is u grad(v).

The product rule proves div(u grad(v)) = grad(u)·grad(v) + u Δv. Applying the actual rectangular divergence theorem retains all four boundary terms. Actual periodicity of the two fields and the actual derivative of v then cancels the angular seam and proves invariance under changing the angular starting point.

The mixed gradient pairing transforms by the same actual positive log-polar Jacobian exp(2t). Genuine area change of variables and the established null-slit removal give the complete round-annulus identity. Compact-parameter continuity proves that the original mixed small-circle flux tends to zero, rather than assuming a zero inner-boundary condition. Actual disk area exhaustion then yields:

    ∫disk (grad(u)·grad(v) + u Δv) dA = ∫boundary u ∂n v ds.

The disk has physical radius exp(b), defined through sqrt(x²+y²), with actual Cartesian product Lebesgue area.

## Exact genuine boundary Hilbert-space identity

Both values and normal derivatives are the previously constructed genuine circle L² classes, with probability Haar measure dθ/(2π). The normal trace uses the disk's increasing-radius outward orientation. The precise complex pairing is proved to be real, with:

    (2π exp(b)) Re⟨trace(u), normal(v)⟩H
      = ∫disk (grad(u)·grad(v) + u Δv) dA.

If v is harmonic on the disk, its mixed normal pairing is the actual integrated gradient pairing. If both u and v are harmonic, symmetry of the latter proves symmetry of their genuine complex H normal-data pairing. Neither boundary symmetry nor a Green identity is an input assumption.

## Scope and verification

The focused local receipt binds ten new sources, the exact unchanged project dependency closure, raw successful logs, and eighteen direct standard-only axiom reports. It uses the pinned Lean 4.28.0 / Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365 runtime, with no whole-repository build or hosted CI.

The global C² Cartesian hypotheses are explicit. This milestone gives the geometric testing identity; it does not yet claim that the normal trace of every smooth harmonic field equals the maximal |V| multiplier. That next step must identify the genuine real and imaginary harmonic disk-mode components with their Fourier traces and use this checked symmetry. Arbitrary weak Sobolev boundary-value existence, the compact exterior cap, determinant gluing, bosonization and arithmetic DRR remain separate.
