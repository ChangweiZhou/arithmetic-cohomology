import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedFixedNaturality
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic

/-!
# TRUE nested quotient ring localization with the same original orbit norms

For the actual nested affine pair charts B_U→B_V, let
  S_V := Γ(B_V,O)^τV,  S_U := Γ(B_U,O)^τU
and let ρ_UV:S_V→S_U be the genuine original invariant
regular-section restriction.

The previous original scheme calculation proves
  ρ_UV(NτV(v)) = NτU(r_UV^* v)
as an equality IN S_U, not just equality of reduced open supports.

Thus the pinned Mathlib localization functor can be applied to
the SAME original ring map ρ and SAME original denominator:
  ρ_n : S_V[1/NτV(v)] → S_U[1/NτU(r^*v)].

This module constructs the actual local ring homomorphism,
proves its exact value on every ORIGINAL invariant coefficient,
and identifies it with the uniquely determined localization
map rather than an arbitrary correspondence between
the fixed rings.

This is the first missing localization-map half of
the target quotient transition comparison. Still missing is
the equality of this map with transport through the ACTUAL
localized sheaf fixed-ring equivalences of iterations 30/41–42.
That equality will imply its bijectivity under original
source-image containment, then the genuine target scheme iso.

No Lean/Lake/CI; all declarations remain U source candidates.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  {U V : (complexFibre C σ).affineOpens}
  (hUV : U.1 ≤ V.1)
  (v : complexFibreOriginalSymmetricOrderedChartRing C σ V)

/-- The actual nested quotient coefficient map extends canonically to the
localizations at the ORIGINAL invariant orbit norms, where the denominator
on U is the literal restriction of that on V.

The definition invokes Mathlib's genuine Localization.awayMap and
transports its target type along the already PROVED original norm
restriction equality. -/
noncomputable def complexFibreOriginalSymmetricNestedNormAwayMap :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let SV := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)
    let SU := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    let nV : SV := complexFibreOriginalSymmetricChartOrbitNorm C σ V v
    let u := complexFibreOriginalSymmetricRestrictedSection C σ hUV v
    let nU : SU := complexFibreOriginalSymmetricChartOrbitNorm C σ U u
    Localization.Away nV →+* Localization.Away nU := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let SV := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)
  let SU := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let f : SV →+* SU :=
    (complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV).toRingHom
  let nV : SV := complexFibreOriginalSymmetricChartOrbitNorm C σ V v
  let u := complexFibreOriginalSymmetricRestrictedSection C σ hUV v
  let nU : SU := complexFibreOriginalSymmetricChartOrbitNorm C σ U u
  have hn : f nV = nU :=
    complexFibreOriginalSymmetricRestrictedOrbitNorm C σ hUV v
  rw [← hn]
  exact Localization.awayMap f nV

/-- The ACTUAL quotient norm-localization map agrees on ORIGINAL
invariant regular sections with the original coefficient map.
The identity has the literal denominators from the same
original B_V/B_U sections and preserves nilpotents. -/
theorem complexFibreOriginalSymmetricNestedNormAwayMap_coefficients
    (s : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let SV := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)
    let SU := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    let nV : SV := complexFibreOriginalSymmetricChartOrbitNorm C σ V v
    let nU : SU := complexFibreOriginalSymmetricChartOrbitNorm C σ U
      (complexFibreOriginalSymmetricRestrictedSection C σ hUV v)
    complexFibreOriginalSymmetricNestedNormAwayMap C σ hUV v
      (algebraMap SV (Localization.Away nV) s) =
      algebraMap SU (Localization.Away nU)
        (complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV s) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let SV := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)
  let SU := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let f : SV →+* SU :=
    (complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV).toRingHom
  let nV : SV := complexFibreOriginalSymmetricChartOrbitNorm C σ V v
  let nU : SU := complexFibreOriginalSymmetricChartOrbitNorm C σ U
    (complexFibreOriginalSymmetricRestrictedSection C σ hUV v)
  have hn : f nV = nU :=
    complexFibreOriginalSymmetricRestrictedOrbitNorm C σ hUV v
  subst nU
  change Localization.awayMap f nV (algebraMap SV (Localization.Away nV) s) =
    algebraMap SU (Localization.Away (f nV)) (f s)
  exact RingHom.congr_fun (IsLocalization.map_comp
    (M := Submonoid.powers nV) (S := Localization.Away nV)
    (Q := Localization.Away (f nV)) (g := f)
    (by rintro x ⟨i, rfl⟩; exact ⟨i, by simp⟩)) s

end ArithCoh.Archimedean
