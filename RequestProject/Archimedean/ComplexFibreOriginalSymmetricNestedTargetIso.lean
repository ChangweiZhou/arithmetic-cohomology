import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedLocalizedAgreement
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedNormSquares
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties

/-!
# The ACTUAL original nested quotient norm-open transition is a scheme isomorphism

For genuine original affine complex-curve opens U⊆V, let
  B_U=U×_ℂU, B_V=V×_ℂV
be the original ordered-pair schemes, r_UV:B_U→B_V their real
open immersion, Q_i=Spec Γ(B_i,O)^τ_i their real local invariant
quotients, and t_UV:Q_U→Q_V the genuine scheme-level quotient
transition proved to commute with the original source maps.

For v∈Γ(B_V), n_V=v τ_V(v), n_U=r_UV*(n_V), write
  t_n : D_Q_U(n_U).toScheme → D_Q_V(n_V).toScheme
for the original restricted target scheme map from iteration 38.

Iterations 41–44 construct the actual equivariant original
source Γ fixed-ring equivalence and prove that the SAME quotient
ring-localization map
  ρ_n: Γ(B_V)^τ[1/n_V] → Γ(B_U)^τ[1/n_U]
agrees with it on ALL original localized coefficients. Hence ρ_n
is bijective whenever the actual original source open D_B_V(n_V)
is contained in the original image of B_U→B_V.

The pinned Mathlib \`SpecMapRestrictBasicOpenIso\` compares the
REAL restricted affine-spectrum morphism
  Spec.map(ρ_UV)|D(n_V)
with the Spec of its SAME localized ring map ρ_n.
Its target is an isomorphism when ρ_n is bijective.
The source is the actual t_n up to the canonical
\`Scheme.isoOfEq\` for the existing preimage-open equality.

This proves TRUE \`IsIso t_n\` on original schemes under
precisely the geometric image-containment hypothesis, without
a hypothetical descent frame or a synthetic ℂ[x,y] curve model.

This is a local quotient transition result. The full t_UV
open immersion and the global separated Sym² still require
the original invariant norm-principal cover/gluing argument.

Source U, no Lean/Lake/CI/kernel certification.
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

/-- The exact original restricted target t_n is the pinned
Zariski morphism restriction of the original global affine
Spec-map t_UV, up to the unique canonical isomorphism of its
ACTUAL preimage open with the actual source norm-basic open.

No pointwise identification is used: the equality follows
after cancelling the real open immersion D_QV(n_V).ι. -/
theorem complexFibreOriginalSymmetricNestedNormQuotientMap_eq_restrict :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let t := complexFibreOriginalSymmetricQuotientTransition C σ hUV
    let WV := complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v
    let WU := complexFibreOriginalSymmetricQuotientNormBasicOpen C σ U
      (complexFibreOriginalSymmetricRestrictedSection C σ hUV v)
    let h := complexFibreOriginalSymmetricQuotientRestrictedNormBasic_preimage
      C σ hUV v
    complexFibreOriginalSymmetricNestedNormQuotientMap C σ hUV v =
      ((originalInvolutiveAffineQuotient
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)).isoOfEq
        h.symm).hom ≫ (t ∣_ WV) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let t := complexFibreOriginalSymmetricQuotientTransition C σ hUV
  let WV := complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v
  let WU := complexFibreOriginalSymmetricQuotientNormBasicOpen C σ U
    (complexFibreOriginalSymmetricRestrictedSection C σ hUV v)
  let h := complexFibreOriginalSymmetricQuotientRestrictedNormBasic_preimage
    C σ hUV v
  let e := ((originalInvolutiveAffineQuotient
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)).isoOfEq h.symm)
  apply (cancel_mono WV.ι).1
  calc
    complexFibreOriginalSymmetricNestedNormQuotientMap C σ hUV v ≫ WV.ι =
        WU.ι ≫ t :=
          originalSchemePullbackOpenMap_fac t WV WU h
    _ = (e.hom ≫ (t ⁻¹ᵁ WV).ι) ≫ t := by
      rw [← Category.assoc, Scheme.isoOfEq_hom_ι]
    _ = e.hom ≫ ((t ⁻¹ᵁ WV).ι ≫ t) := by
      rw [Category.assoc]
    _ = e.hom ≫ ((t ∣_ WV) ≫ WV.ι) := by
      rw [morphismRestrict_ι]
    _ = (e.hom ≫ (t ∣_ WV)) ≫ WV.ι := by rw [Category.assoc]

/-- Under the SAME original geometric containment as the
source norm-open isomorphism, the SPECIFIC original localized
quotient target map t_n is a TRUE SCHEME ISOMORPHISM.

The argument compares it to the pinned
SpecMapRestrictBasicOpenIso for the ACTUAL quotient
coefficient ring map, whose localization was proved
bijective in iteration 44. -/
theorem complexFibreOriginalSymmetricNestedNormQuotientMap_isIso
    (hContained :
      complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v ≤
        (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV).opensRange) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    IsIso (complexFibreOriginalSymmetricNestedNormQuotientMap
      C σ hUV v) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let SV := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)
  let SU := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let f : CommRingCat.of SV ⟶ CommRingCat.of SU :=
    CommRingCat.ofHom
      (complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV).toRingHom
  let nV : SV := complexFibreOriginalSymmetricChartOrbitNorm C σ V v
  let nU : SU := complexFibreOriginalSymmetricChartOrbitNorm C σ U
    (complexFibreOriginalSymmetricRestrictedSection C σ hUV v)
  have hn : f.hom nV = nU :=
    complexFibreOriginalSymmetricRestrictedOrbitNorm C σ hUV v
  letI : IsIso (CommRingCat.ofHom
      (Localization.awayMap f.hom nV)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (by
      simpa only [hn] using
        (complexFibreOriginalSymmetricNestedNormAwayMap_bijective
          C σ hUV v hContained))
  haveI hSpec : IsIso
      (Spec.map (CommRingCat.ofHom
        (Localization.awayMap f.hom nV))) := by
    infer_instance
  have hRest : IsIso (Spec.map f ∣_ PrimeSpectrum.basicOpen nV) := by
    exact (MorphismProperty.arrow_mk_iso_iff
      (P := @IsIso)
      (SpecMapRestrictBasicOpenIso f nV)).mpr hSpec
  let WV := complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v
  let h := complexFibreOriginalSymmetricQuotientRestrictedNormBasic_preimage
    C σ hUV v
  let e := ((originalInvolutiveAffineQuotient
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)).isoOfEq h.symm)
  change IsIso (complexFibreOriginalSymmetricNestedNormQuotientMap C σ hUV v)
  rw [complexFibreOriginalSymmetricNestedNormQuotientMap_eq_restrict]
  haveI : IsIso e.hom := inferInstance
  change IsIso (e.hom ≫ (Spec.map f ∣_ PrimeSpectrum.basicOpen nV))
  infer_instance

end ArithCoh.Archimedean
