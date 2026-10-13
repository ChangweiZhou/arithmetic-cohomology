import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedTargetIso
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The ACTUAL original finite invariant quotient has a surjective underlying scheme map

Let U be an ACTUAL affine open of the arithmetic curve's complex
fibre and B_U=U×_(Spec ℂ)U its genuine ordered-pair scheme.
Let A_U=Γ(B_U, O), τ_U the original factor-exchange scheme
involution, and S_U=A_U^τU its fixed SUBALGEBRA.

The previously constructed map
  q_U : B_U ≅ Spec A_U → Spec S_U
is not assumed to be surjective merely because it is finite.
Here we prove it by ORIGINAL ring geometry:

- the literal inclusion S_U→A_U is injective, because
  S_U is the true subtype of invariant sections;
- the explicit quadratic equation from the already
  constructed original involution proves that A_U is
  integral over S_U, including nilpotents;
- pinned Mathlib RingHom.IsIntegral.comap_surjective
  (lying over for an integral injective homomorphism)
  then makes Spec A_U→Spec S_U SURJECTIVE;
- transport this result along the ACTUAL original
  B_U.isoSpec isomorphism.

Thus EVERY underlying scheme point of the *actual*
original local symmetric quotient target has a genuine
scheme-point preimage in the original ordered chart B_U.
This is not merely existence of complex-rational points.

This is an essential precursor to descending the original
τ-stable norm-principal Zariski cover from B_U to its
actual quotient Q_U; the covering statement is separate.

Source candidate U: no Lean/Lake/CI/kernel check.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)

/-- The literal inclusion of the real original
invariant coordinate algebra S_U⊂A_U is integral
AND injective; the integral part follows from the
explicit original quadratic norm/trace relation. -/
theorem complexFibreOriginalSymmetricFixedInclusion_integral_injective :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
    let S := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    (Subalgebra.val S).toRingHom.IsIntegral ∧
      Function.Injective ((Subalgebra.val S).toRingHom : S →+* A) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
  let τ := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
  let S := originalInvolutiveFixedSubalgebra τ
  letI : Algebra S A := inferInstance
  have hInt : Algebra.IsIntegral S A :=
    originalInvolutiveFixedSubalgebra_isIntegral τ
      (complexFibreOriginalSymmetricOrderedChartRingSwap_involutive C σ U)
  constructor
  · change (algebraMap S A).IsIntegral
    exact algebraMap_isIntegral_iff.mpr hInt
  · exact Subtype.val_injective

/-- Lying-over for the SAME original fixed-ring inclusion:
every prime of the original S_U is contraction of an
actual prime of A_U, with no domain/reduced/char-2 premise. -/
theorem complexFibreOriginalSymmetricInvariantSpecMap_surjective :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    Function.Surjective
      (complexFibreOriginalSymmetricOrderedChartInvariantSpecMap C σ U) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
  let S := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let f : S →+* A := (Subalgebra.val S).toRingHom
  have h := complexFibreOriginalSymmetricFixedInclusion_integral_injective C σ U
  have H : Function.Surjective (PrimeSpectrum.comap f) :=
    RingHom.IsIntegral.comap_surjective h.1 h.2
  simpa only [complexFibreOriginalSymmetricOrderedChartInvariantSpecMap,
    Spec.map_apply] using H

/-- The specific original scheme q_U:B_U→Spec(A_U^τ)
is surjective on ALL underlying scheme points.
This is obtained by the true original affine-spectrum
comparison B_U≅Spec A_U followed by lying over. -/
theorem complexFibreOriginalSymmetricPairQuotientChart_surjective :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    Function.Surjective (complexFibreOriginalSymmetricPairQuotientChart C σ U) := by
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  letI : IsAffine B :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let p := complexFibreOriginalSymmetricOrderedChartInvariantSpecMap C σ U
  have hp : Function.Surjective p :=
    complexFibreOriginalSymmetricInvariantSpecMap_surjective C σ U
  intro y
  obtain ⟨x, hx⟩ := hp y
  refine ⟨B.isoSpec.inv x, ?_⟩
  change (B.isoSpec.hom ≫ p) (B.isoSpec.inv x) = y
  rw [Scheme.Hom.comp_apply]
  simpa using hx

end ArithCoh.Archimedean
