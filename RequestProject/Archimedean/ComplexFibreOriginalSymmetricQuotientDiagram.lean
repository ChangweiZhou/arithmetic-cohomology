import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientImageIntersection
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Restrict

/-!
# The ACTUAL original symmetric quotient atlas is a FUNCTOR of affine opens

The original complex curve has a category of genuine affine Zariski
opens ordered by inclusion. For every such U, earlier original
modules construct the real scheme
  Q_U := Spec (Γ(U×_ℂU, O)^swap).
For every genuine inclusion U⊆V they construct the map
  t_UV : Q_U → Q_V
dual to the ACTUAL invariant regular-section restriction.
The transitions are open immersions at source level
(iteration 51) and satisfy strict composition (iteration 35).

The missing categorical producer is a FUNCTOR
  Q : (original complex curve).affineOpens ⥤ Scheme
whose maps are the SAME t_UV—not a diagram obtained by
postulating a global quotient.

This source supplies the map-identity leaf from the actual
original ordered-product pullback identity, the fixed-subalgebra
section-map identity, and the canonical Spec functor, then uses
the already-built nested transition cocycle to construct Q.

Further proof must show (Q ⋙ Scheme.forget).IsLocallyDirected
using the ACTUAL quotient image intersections of iteration 55
and then construct its Scheme colimit. This file does NOT assume
or assert the colimit already is the canonical Sym² quotient.

No Lean/Lake/CI; source candidate U only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The ORIGINAL product-chart restriction associated to
the identity affine-open inclusion is literally the
identity SCHEME morphism. -/
theorem complexFibreOriginalSymmetricOrderedChartRestrict_id
    (U : (complexFibre C σ).affineOpens) :
    complexFibreOriginalSymmetricOrderedChartRestrict C σ
        (le_refl U.1) =
      𝟙 (complexFibreOriginalSymmetricOrderedChart C σ U) := by
  apply pullback.hom_ext
  · rw [complexFibreOriginalSymmetricOrderedChartRestrict_first]
    simp [complexFibreOriginalSymmetricChartCurveRestrict,
      Scheme.homOfLE_rfl]
  · rw [complexFibreOriginalSymmetricOrderedChartRestrict_second]
    simp [complexFibreOriginalSymmetricChartCurveRestrict,
      Scheme.homOfLE_rfl]

/-- The ORIGINAL fixed-subalgebra restriction on
the identity inclusion is the identity ring map,
including nilpotent elements. -/
theorem complexFibreOriginalSymmetricPairInvariantRestriction_id
    (U : (complexFibre C σ).affineOpens) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricPairInvariantRestriction C σ
        (le_refl U.1) =
      AlgHom.id ℂ
        (originalInvolutiveFixedSubalgebra
          (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ
    (le_refl U.1)
  apply AlgHom.ext
  intro s
  apply Subtype.ext
  have h := congrArg (fun g : B ⟶ B => g.appTop.hom (s : A))
    (complexFibreOriginalSymmetricOrderedChartRestrict_id C σ U)
  simpa only [complexFibreOriginalSymmetricPairInvariantRestriction,
    originalInvolutiveFixedSubalgebra_map_apply,
    complexFibreOriginalSymmetricOrderedChartRestrictAlgHom,
    affineSectionPullbackAlgHom_apply, Scheme.Hom.id_appTop,
    CommRingCat.id_apply] using h

/-- The TRUE original fixed-quotient transition t_UU on
the identity curve-open inclusion equals the identity
SCHEME morphism, not just identity on closed points. -/
theorem complexFibreOriginalSymmetricQuotientTransition_id
    (U : (complexFibre C σ).affineOpens) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricQuotientTransition C σ
        (le_refl U.1) =
      𝟙 (originalInvolutiveAffineQuotient
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  change
    Spec.map (CommRingCat.ofHom
      (complexFibreOriginalSymmetricPairInvariantRestriction C σ
        (le_refl U.1)).toRingHom) = 𝟙 _
  rw [← Spec.map_id, Spec.map_inj]
  rw [complexFibreOriginalSymmetricPairInvariantRestriction_id C σ U]
  simp

/-- The genuine original quotient *scheme diagram*, indexed
by actual original complex-curve affine Zariski opens with
transition maps EXACTLY those built from original Γ invariants.
No global Sym² quotient is presupposed. -/
noncomputable def complexFibreOriginalSymmetricQuotientDiagram :
    (complexFibre C σ).affineOpens ⥤ Scheme where
  obj U := by
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    exact originalInvolutiveAffineQuotient
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  map {U V} h := by
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    exact complexFibreOriginalSymmetricQuotientTransition C σ h.le
  map_id U := by
    simpa using complexFibreOriginalSymmetricQuotientTransition_id C σ U
  map_comp {U V W} f g := by
    simpa using
      (complexFibreOriginalSymmetricQuotientTransition_comp
        C σ f.le g.le).symm

/-- Every map in this ACTUAL original scheme diagram is
an open immersion, by the earlier global quotient
localization + source-cover argument (iteration 51). -/
theorem complexFibreOriginalSymmetricQuotientDiagram_map_isOpenImmersion
    {U V : (complexFibre C σ).affineOpens} (f : U ⟶ V) :
    IsOpenImmersion
      ((complexFibreOriginalSymmetricQuotientDiagram C σ).map f) := by
  exact complexFibreOriginalSymmetricQuotientTransition_isOpenImmersion C σ f.le

end ArithCoh.Archimedean
