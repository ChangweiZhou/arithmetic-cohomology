# The actual Cauchy kernel and smooth convolution

Both implementation modules and their plain-import audits passed Lean 4.28.0. All 13 named closures are exactly `propext`, `Classical.choice` and `Quot.sound`; the adjacent receipt records exact sources and successful commands. No full repository build was run.

`complexInv_integrableOn_ball` and `complexInv_locallyIntegrable` prove that the genuine reciprocal function on the complex plane is locally integrable for ordinary complex Lebesgue volume. The proof uses polar coordinates and the actual Jacobian to control its integrable singularity. Lean's value at zero is the explicit totalized reciprocal value zero; this single value does not remove the singular integrability obligation.

The normalization is `cauchyKernel z = (π : ℂ)⁻¹ * z⁻¹`. `cauchyKernel_locallyIntegrable` proves its local integrability. The transform is the actual convolution

    cauchyTransform f z = ∫ ζ, cauchyKernel ζ * f (z - ζ).

For compactly supported continuous f, the integrand is genuinely integrable. For compactly supported smooth f, `cauchyTransform_contDiff` proves the transform smooth. `cauchyTransform_hasFDerivAt` and `_fderiv_apply` identify the actual real Fréchet derivative with the integral of the derivative of f; no derivative of the singular kernel is assumed.

For compactly supported C¹ f, `cauchyTransform_localDbar` proves the literal identity

    localDbar (cauchyTransform f) z =
      ∫ ζ, cauchyKernel ζ * localDbar f (z - ζ).

`cauchyTransform_localDbar_eq_transform` states this as commuting the actual local Wirtinger operator with this convolution.

This checkpoint does not yet prove that the right side equals f(z). That requires the genuine fundamental identity for compactly supported test functions, ∫ z, z⁻¹ * localDbar φ z = -π * φ(0), with the project's orientation and normalization. That identity and the ensuing local dbar solvability are being proved separately. No distributional solver, Dolbeault exactness, sheaf-cohomology comparison or Hodge/Quillen conclusion is assumed here.
