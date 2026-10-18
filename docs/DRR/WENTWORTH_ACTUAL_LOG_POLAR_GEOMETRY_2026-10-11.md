# Actual Cartesian geometry behind Wentworth's logarithmic collar

Source: Wentworth (2008), §3, pp.343–344, https://www.math.umd.edu/~raw/papers/bose.pdf. This extends the checked real collar Green identity, actual circle traces and maximal-domain smooth-trace producers. It proves the actual geometric coordinate conversions needed to attach those formulas to a Euclidean annulus.

## The field and its derivatives are actual functions

For p = (t,θ), `logPolar p = (exp(t) cos(θ), exp(t) sin(θ))` in the Cartesian plane ℝ × ℝ. For a real field u, `logPullback u = u ∘ logPolar`. The map is smooth and the pulled-back field is genuinely 2π-periodic. No Fourier coefficient data or putative coordinate derivative is supplied.

The two first derivatives follow from the actual Fréchet chain rule. Their squares give:

    |∇(u ∘ logPolar)|² = exp(2t) (|∇u|² ∘ logPolar).

For a C² Cartesian field, differentiating the actual first-derivative formulas again proves:

    Δ(u ∘ logPolar) = exp(2t) (Δu ∘ logPolar).

The linear and mixed terms cancel algebraically. Cartesian harmonicity therefore produces the exact flat-coordinate harmonicity required by the existing collar Green theorem. The radius-squared identity is also proved directly.

## Actual positive Jacobian and Lebesgue area

The derivative of `logPolar` is the composition of the actual derivative of (t,θ) ↦ (exp(t),θ) with Mathlib's ordinary polar-coordinate derivative. Taking its determinant proves:

    det(D logPolar)(t,θ) = exp(2t) > 0.

Thus the energy and Laplacian factors coincide with the absolute determinant of the actual coordinate derivative. They are not independent normalization assumptions.

On the strip ℝ × (−π,π), injectivity follows from the actual polar-coordinate partial homeomorphism and injectivity of exp. For every measurable subset s of this strip, Mathlib's proved Jacobian theorem gives the genuine Cartesian Lebesgue-area change of variables:

    ∫ over logPolar(s) g(z) dz = ∫ over s exp(2t) g(logPolar(t,θ)) dt dθ.

Combining the proved factors identifies the actual Cartesian Dirichlet-energy integral and the full Green integrand ∫(|∇u|² + u Δu) on the image region with their flat-coordinate integrals. The area is ordinary product Lebesgue measure, not the probability-normalized boundary Haar measure. This is consistent with the existing boundary convention dθ/(2π), physical arc length ε dθ, and the negative increasing-radius normal on the inner boundary of an exterior domain.

## Scope and verification

The focused receipt binds ten new sources, their raw successful logs, unchanged direct geometric dependencies and twenty-two standard-only axiom reports. Lean 4.28.0 and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365 match the branch pins. No whole-repository build or hosted CI is claimed.

The integral theorem is on actual images of measurable injective-chart subsets. This milestone does not yet identify those images with complete annuli modulo their angular slit, eliminate the inner radius to obtain disk Green, or prove the compact exterior cap's Green formula. Those are the next geometric attachments. It does not construct arbitrary Sobolev harmonic extensions or an exterior DtN operator, prove determinant limits, bosonization, or arithmetic DRR.
