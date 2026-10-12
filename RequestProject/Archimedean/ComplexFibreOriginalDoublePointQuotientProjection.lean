import RequestProject.Archimedean.ComplexFibreOriginalDoublePointAffineSheaf

/-!
# Original doubled-point sheaf quotient has the ACTUAL projection map

The previous original affine geometric construction establishes the
categorical cokernel identification

   coker( I_D ↪ O_W ) ≅ tilde( Γ(W,O_W)/I_D )

with I_D the genuine point-product ideal of the original complex
curve, including at the repeated point.

A sheaf isomorphism *without* a map-level projection equality is
not sufficient for Faltings's canonical determinant insertion.
This source proves the unit/cokernel projection square COMMUTES
with the ACTUAL quotient map on the original structure-sheaf
sections, first at the genuine ModuleCat level, then after
the original tilde sheafification.

All maps come from the already constructed actual scheme-theoretic
closed immersion and its original affine section ring. There
are no freely chosen quotient isomorphisms or compatibility inputs.

This is a local original affine projection comparison. The
relative two-point universal divisor, arbitrary-chart descent,
two-degree S6 insertion, and arithmetic base-change remain open.
Source only, no Lean compiler invoked.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (z w : ℂ)
  (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
  (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)

/-- The original closed-immersion kernel's module cokernel
isomorphism carries the ACTUAL cokernel projection to the
original scheme-section quotient projection, literally. -/
theorem complexFibreOriginalDoublePointModuleCokernelIso_projection :
    cokernel.π (complexFibreOriginalDoublePointIdealInclusion
      C σ hSmooth p W i a hW r z w hz hw) ≫
    (complexFibreOriginalDoublePointModuleCokernelIso
      C σ hSmooth p W i a hW r z w hz hw).hom =
    complexFibreOriginalDoublePointQuotientProjection
      C σ hSmooth p W i a hW r z w hz hw := by
  simp only [complexFibreOriginalDoublePointModuleCokernelIso,
    Iso.trans_hom, ← Category.assoc,
    ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  change
    Submodule.quotEquivOfEq _ _
      (Submodule.range_subtype
        (complexFibreOriginalDoublePointKernelIdeal
          C σ hSmooth p W i a hW r z w hz hw))
      (Submodule.Quotient.mk s) = Submodule.Quotient.mk s
  rfl

/-- The sheafification preserves the original quotient
projection EXACTLY on the canonical cokernel map:
coker(tilde I→tilde S)→tilde(S/I) sends the original
π to tilde(original quotient projection).

This is the genuine map identity required before replacing
the original exact sheaf row by a determinant insertion row. -/
theorem complexFibreOriginalDoublePointSheafCokernelIso_projection :
    cokernel.π ((tilde.functor
      (complexFibreOriginalDoublePointBaseRing C σ hSmooth p W i a hW r)).map
      (complexFibreOriginalDoublePointIdealInclusion
        C σ hSmooth p W i a hW r z w hz hw)) ≫
    (complexFibreOriginalDoublePointSheafCokernelIso
      C σ hSmooth p W i a hW r z w hz hw).hom =
    (tilde.functor
      (complexFibreOriginalDoublePointBaseRing C σ hSmooth p W i a hW r)).map
      (complexFibreOriginalDoublePointQuotientProjection
        C σ hSmooth p W i a hW r z w hz hw) := by
  let R := complexFibreOriginalDoublePointBaseRing C σ hSmooth p W i a hW r
  let F := tilde.functor R
  letI : F.IsLeftAdjoint := (tilde.adjunction (R := R)).isLeftAdjoint
  change
    cokernel.π (F.map
      (complexFibreOriginalDoublePointIdealInclusion
        C σ hSmooth p W i a hW r z w hz hw)) ≫
      ((PreservesCokernel.iso F
        (complexFibreOriginalDoublePointIdealInclusion
          C σ hSmooth p W i a hW r z w hz hw)).inv ≫
        F.map (complexFibreOriginalDoublePointModuleCokernelIso
          C σ hSmooth p W i a hW r z w hz hw).hom) =
      F.map (complexFibreOriginalDoublePointQuotientProjection
        C σ hSmooth p W i a hW r z w hz hw)
  rw [← PreservesCokernel.π_iso_hom, Category.assoc,
    Iso.hom_inv_id_assoc, ← Functor.map_comp,
    complexFibreOriginalDoublePointModuleCokernelIso_projection]

end ArithCoh.Archimedean
