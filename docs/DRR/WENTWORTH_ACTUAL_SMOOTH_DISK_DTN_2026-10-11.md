# Actual smooth harmonic disk DtN equals the maximal circle multiplier

Source: Wentworth (2008), §3, Remark 3.2, p.343, https://www.math.umd.edu/~raw/papers/bose.pdf. This strengthens the earlier single-mode and geometric graph-core realization with the operator identity for every original globally C² real Cartesian field harmonic on the complete round disk.

## Geometric inputs remain explicit

Let u : ℝ × ℝ → ℝ be globally C² and satisfy the actual Cartesian Laplacian equation on the round disk of radius ε = exp(b). Both trace(u) and normal(u) are the genuine complex circle L² classes of the actual value and increasing-radius outward derivative. Boundary H uses probability Haar measure dθ/(2π).

The geometric hypotheses are imposed on the original field. No Fourier coefficient relation, normal-data symmetry, Green identity or maximal-domain membership is supplied as a premise. The radius is strictly positive automatically. Global Cartesian regularity is stronger than regularity only on a disk neighborhood, and no extension theorem is asserted here.

## Actual harmonic testing fields

The existing signed disk modes are genuine holomorphic/antiholomorphic complex polynomials. A new second-Fréchet-derivative bridge identifies the explicit Cartesian coordinate Laplacian with Mathlib's Euclidean complex-plane Laplacian. It uses the actual continuous linear coordinate equivalence, not an identification of the product norm with the Euclidean norm.

Consequently the real and imaginary components of each polynomial are globally C² real Cartesian fields satisfying the exact coordinate PDE. Their geometric boundary values and actual radial derivatives are proved directly from the original polynomial identities. Passing through continuous quotient-circle maps and the actual toLp map identifies their H traces and normal traces with the real and imaginary components of the signed Fourier mode. Recombining the two components recovers the entire complex mode, for every n ∈ ℤ.

## Green testing gives the normal coefficient law

The checked bilinear disk Green theorem gives symmetry of the actual mixed normal pairing for u and each harmonic test component. The test component's actual normal derivative has factor |n|/ε. Recombining both components therefore proves:

    coefficient(normal(u), n) = (|n|/ε) coefficient(trace(u), n).

This proof works for both signs of n and for n = 0. In particular, the actual normal trace has zero constant Fourier coefficient; the original boundary value is not required to have zero average.

## The maximal operator identity

The genuine smooth boundary trace belongs to the previously constructed exact maximal |V| domain by the independently proved angular Fourier differentiation and ℓ² summability theorem. Fourier coefficient extensionality now yields:

    ε · normal(u) = |V|(trace(u)).

The domain membership is part of the constructed right-hand side. This is the actual smooth-field form of the scaled disk DtN law in Wentworth Remark 3.2, extending the earlier result on individual polynomial modes and their graph approximations.

## Verification and remaining scope

The focused receipt binds seven new sources, exact unchanged project dependencies, successful raw logs and eighteen direct standard-only axiom reports under Lean 4.28.0 and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365. No whole-repository build or hosted CI is claimed.

The theorem concerns real Cartesian fields embedded in the complex boundary Hilbert space. It does not assert construction of an arbitrary weak Sobolev harmonic extension, nor independently identify a weak Sobolev space with the maximal Fourier domain. The compact exterior cap, global exterior DtN map, determinant gluing, bosonization and arithmetic DRR remain separate work.
