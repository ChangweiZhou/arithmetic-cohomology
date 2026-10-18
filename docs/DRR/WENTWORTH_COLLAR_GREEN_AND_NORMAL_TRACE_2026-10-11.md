# Actual collar Green identity and exterior-oriented circle normal trace

This builds on the actual circle/disk checkpoints f24d243a and b59d2b31. The source target is the geometric boundary-energy calculation in Wentworth (2008), §3, Lemma 3.3, pp.343–344, in particular the opposite signs of the disk and exterior normals. Primary source: https://www.math.umd.edu/~raw/papers/bose.pdf.

## Actual geometric and analytic inputs

The field `u : ℝ × ℝ → ℝ` is an actual C² function in logarithmic-radius/angular coordinates `(t,θ)`. Its partial derivatives are evaluations of the actual Fréchet derivative on `(1,0)` and `(0,1)`. Its coordinate Laplacian is the sum of the iterated partial derivatives. The gradient energy density is the sum of their squares. No derivative arrays, Green equality, or positivity of a proposed operator are supplied as structure fields.

The local collar is the finite rectangle `[a,b] × [0,T]`, with product Lebesgue measure. The statements assume global C² regularity of the coordinate function; this is stronger than regularity only on a neighborhood of the rectangle. The harmonic statements assume that its actual coordinate Laplacian vanishes on this rectangle. They do not claim existence of such a field for arbitrary prescribed boundary data.

## Green identity from actual boundary calculus

`divergence_flux` computes div(u ∇u) = |∇u|² + u Δu using the product rule. `rectangle_green` applies Mathlib's proved planar divergence theorem, retaining all four boundary sides with their outward signs.

`dy_periodic` derives angular periodicity of the actual angular derivative from periodicity of u, by the derivative translation rule. It is not an extra assumption. Consequently `periodic_collar_green` cancels the two angular seams. `harmonic_collar_energy` identifies the remaining end-flux difference with the actual nonnegative bulk integral. `harmonic_collar_flux_mono` is the resulting monotonicity theorem.

These statements concern the flat logarithmic cylinder. A separate global geometric identification with the conformal Dirichlet integral of a punctured compact surface is still required; it is not concealed in a definition.

## The existing circle L² space and the exact factors

`periodicTraceMap` descends a continuous real 2π-periodic function, embedded into ℂ, to the actual quotient `AddCircle (2π)`. `periodicTrace` then takes its genuine L² class in `WentworthCircle.H`, the same complex probability-Haar space used by the two-sided Fourier transform. The values agree with the original function on the angular fundamental interval.

`periodicTrace_inner` proves that its circle inner product is the complex embedding of `(1/(2π)) ∫ f(θ)g(θ) dθ`. This records, rather than suppresses, the conversion between the normalized Hilbert space and Wentworth's angular measure.

`hasDerivAt_radial` proves the chain rule for the actual polar-radius field `U(r,θ)=u(log r,θ)`: its derivative is `r⁻¹ ∂ₜu`. `innerNormal` is defined as the negative of this actual derivative. This is the exterior/inner-boundary orientation, with the normal pointing towards decreasing radius. The geometric interpretation uses a positive radius; the intermediate derivative identity only needs a nonzero radius.

`innerNormalTrace` descends this actual normal derivative into the same circle L² space. Its pairing with `boundaryTrace` is proved to satisfy

    (2π ε) Re〈boundaryTrace, innerNormalTrace〉 = −normalFlux(log ε).

The radius, full angular length, normalized Haar measure, and sign are all explicit. This trace is not assigned an eigenvalue to imitate a DtN operator.

## Positivity and its exact boundary hypothesis

`innerNormalTrace_energy` assumes that the literal coordinate Laplacian vanishes on `[log ε,b] × [0,2π]`, ε > 0, and that the outer end flux at b is zero. It proves that the actual normal pairing, multiplied by 2πε, is the bulk energy. `innerNormalTrace_nonneg` follows from nonnegativity of that energy integral.

The zero-outer-flux condition is stated explicitly. It is appropriate for a finite collar with an appropriate homogeneous outer boundary condition. It has not been derived from attaching Wentworth's arbitrary compact exterior component. The fields here are real; their traces sit in the complex Fourier space through the real embedding. A componentwise extension to general complex harmonic fields is not claimed in this checkpoint.

## Verification and remaining critical path

The focused local receipt binds eight new source files, the unchanged circle Fourier source, raw direct-check logs, and sixteen standard-only axiom reports. Lean 4.28.0 and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365 match the branch pins. No whole-repository build or hosted CI is claimed.

Remaining work includes attaching the compact exterior's actual Green formula, constructing Sobolev boundary-value solutions and the exterior Dirichlet-to-Neumann operator, connecting that operator to the maximal-domain harmonic continuation estimate, and then the trace-ideal/determinant comparison in Proposition 3.5 and Corollary 3.6. The bosonization coefficient and global arithmetic DRR are not proved here.
