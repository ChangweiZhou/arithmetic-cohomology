# The actual line Dolbeault kernel is holomorphic

The two new implementation modules and plain-import audits passed Lean 4.28.0. All 12 named axiom closures contain exactly `propext`, `Classical.choice` and `Quot.sound`. The adjacent receipt records source hashes and actual successful commands. No full repository build was run.

## Local Cauchy–Riemann criterion

`localDbarForm_eq_zero_iff_differentiableAt` proves

    DifferentiableAt ℝ f z →
      (localDbarForm f z = 0 ↔ DifferentiableAt ℂ f z).

The proof computes the literal anti-complex coefficient of the actual real Fréchet derivative and applies the Cauchy–Riemann equivalence. Real differentiability is essential: Lean's totalized derivative is zero for non-differentiable functions, which alone would give a false holomorphicity criterion.

On an open set, `localDbarForm_eq_zero_on_iff_analyticOnNhd` derives analyticity from zero dbar and real differentiability there. Smoothness or analyticity outside that set is not required.

## Actual global line coefficients

For the established curve data, smooth generic fibre and an actual smooth degree-zero line descent section f, `complexFibreGlobalLineDbar_eq_zero_iff_differentiableOn` and `complexFibreGlobalLineDbar_eq_zero_iff_analyticOnNhd` characterize the kernel using the chosen representative on every actual chart target. Their real differentiability comes from the input section's proved target smoothness.

`complexFibreGlobalLineDbar_eq_zero_iff_analyticOnNhd_of_representatives` proves the same statement for any family of representatives agreeing with f on those targets. It adds no smoothness premise for the replacement representatives: their local agreement with the original smooth coefficients supplies the needed regularity on the open target.

`complexFibreHolomorphicLineZeroSubmodule` is defined intrinsically by existence of analytic representatives of the actual target coefficients. The main endpoint is the literal submodule equality

    complexFibreHolomorphicLineZeroSubmodule C σ hSmooth L =
      LinearMap.ker (complexFibreGlobalLineDbar C σ hSmooth L).

Thus holomorphicity is proved from differentiation, rather than inserted as an assumption into the kernel construction. As in the preceding line descent checkpoint, locally rank-one L supplies the already checked covering property of the actual frame-chart index.

## Remaining comparisons

This identifies the kernel inside the constructed smooth coefficient space. It does not assert that every such holomorphic section comes from a global algebraic section, identify H¹ with algebraic sheaf cohomology, prove local dbar solvability, construct harmonic representatives or a Quillen metric, or prove full DRR. The actual algebraic-section realization and graded-complex construction continue separately.
