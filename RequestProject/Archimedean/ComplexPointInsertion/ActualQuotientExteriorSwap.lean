import RequestProject.Archimedean.ComplexPointInsertion.ActualSupportedQuotientSwap
import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapCohomology
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorOppositeRows
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionMapEquations

/-! Actual supported quotient exterior comparison. All crossing maps come from
original sheaf maps, and finiteness is derived from supported quotient fibres. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration
open scoped TensorProduct

namespace ArithCoh.Archimedean.ComplexPointInsertion.ActualQuotientExteriorSwap
open PointPair ActualSupportedQuotientSwap

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [hExtX : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ))
      AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (hne : p ≠ q)
  (N : (complexFibre C σ).Modules)

/-- The actual cross restriction is an isomorphism by disjoint point support. -/
def crossIso : Q1 C σ p q N ≅ Q2 C σ p N := by
  letI := DistinctPointKernelSwap.crossRestriction_isIso
    (complexFibreMap C σ) p.val q.val p.property q.property
    (point_val_ne C σ p q hne) N
  exact asIso (GenericPairedKernelSwap.crossRestriction p.val q.val N)

/-- Canonical complex-linear H0 of the original cross restriction. -/
def crossH0 : pointH C σ (Q1 C σ p q N) 0 ≃ₗ[ℂ]
    pointH C σ (Q2 C σ p N) 0 :=
  ActualSwapCohomology.cohomologyEquiv (pairBase C σ) (crossIso C σ p q hne N) 0

/-- Canonical complex-linear H0 of the original total cokernel swap. -/
def totalH0 : pointH C σ (QT C σ p q N) 0 ≃ₗ[ℂ]
    pointH C σ (QT C σ q p N) 0 :=
  ActualSwapCohomology.cohomologyEquiv (pairBase C σ)
    (totalQuotientSwap C σ p q hne N) 0

variable
  [hExtP : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ)))
      AddCommGrpCat.{0})]
  [hInjP : EnoughInjectives
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ)))
      AddCommGrpCat.{0})]
  (hN : LocallyRankOne N)
  (hMq : LocallyRankOne (middle C σ q N))
  (hMp : LocallyRankOne (middle C σ p N))

/-- First original crossing square on H0, derived from the sheaf equality. -/
theorem crossH0_square :
    (quotientH0Row C σ q p N hN hMp).q.comp
      ((totalH0 C σ p q hne N).toLinearMap.comp
        (quotientH0Row C σ p q N hN hMq).i) =
      (crossH0 C σ p q hne N).toLinearMap := by
  change (cohomologyLinearMap (pairBase C σ) _ 0).comp
    ((cohomologyLinearMap (pairBase C σ) _ 0).comp
      (cohomologyLinearMap (pairBase C σ) _ 0)) =
    cohomologyLinearMap (pairBase C σ)
      (GenericPairedKernelSwap.crossRestriction p.val q.val N) 0
  rw [← moduleMap_comp, ← moduleMap_comp, Category.assoc,
    supportedFiltration_swap_cross C σ p q hne N hN hMq hMp]

/-- The inverse original crossing square on H0. -/
theorem crossH0_inv_square :
    (quotientH0Row C σ p q N hN hMq).q.comp
      ((totalH0 C σ p q hne N).symm.toLinearMap.comp
        (quotientH0Row C σ q p N hN hMp).i) =
      (crossH0 C σ q p hne.symm N).toLinearMap := by
  change (cohomologyLinearMap (pairBase C σ) _ 0).comp
    ((cohomologyLinearMap (pairBase C σ) _ 0).comp
      (cohomologyLinearMap (pairBase C σ) _ 0)) =
    cohomologyLinearMap (pairBase C σ)
      (GenericPairedKernelSwap.crossRestriction q.val p.val N) 0
  rw [← moduleMap_comp, ← moduleMap_comp, Category.assoc,
    supportedFiltration_swap_inv_cross C σ p q hne N hN hMq hMp]

/-- Actual supported quotient exterior swap. Neither crossing squares nor
finite-dimensional instances are supplied as extra hypotheses. -/
theorem quotientExterior_swap
    (u : TopExterior (pointH C σ (Q1 C σ p q N) 0))
    (v : TopExterior (pointH C σ (Q2 C σ q N) 0)) :
    topExteriorTransport (totalH0 C σ p q hne N)
        (quotientExterior C σ p q N hN hMq (u ⊗ₜ[ℂ] v)) =
      (-1 : ℂ) ^
        (Module.finrank ℂ (pointH C σ (Q1 C σ p q N) 0) *
          Module.finrank ℂ (pointH C σ (Q2 C σ q N) 0)) •
        quotientExterior C σ q p N hN hMp
          (topExteriorTransport (crossH0 C σ q p hne.symm N).symm v ⊗ₜ[ℂ]
            topExteriorTransport (crossH0 C σ p q hne N) u) := by
  letI := Q1_H0_finite C σ p q N hMq
  letI := Q2_H0_finite C σ q N hN
  letI := QT_H0_finite C σ p q N hN hMq
  letI := Q1_H0_finite C σ q p N hMp
  letI := Q2_H0_finite C σ p N hN
  letI := QT_H0_finite C σ q p N hN hMp
  have H := rowExterior_opposite_tmul
    (U := pointH C σ (Q1 C σ p q N) 0)
    (T := pointH C σ (QT C σ p q N) 0)
    (V := pointH C σ (Q2 C σ q N) 0)
    (U' := pointH C σ (Q1 C σ q p N) 0)
    (T' := pointH C σ (QT C σ q p N) 0)
    (V' := pointH C σ (Q2 C σ p N) 0)
    (quotientH0Row C σ p q N hN hMq) (quotientH0Row C σ q p N hN hMp)
    (totalH0 C σ p q hne N) (crossH0 C σ p q hne N)
    (crossH0 C σ q p hne.symm N)
    (crossH0_square C σ p q hne N hN hMq hMp)
    (crossH0_inv_square C σ p q hne N hN hMq hMp) u v
  simpa only [← quotientExterior_eq_formula C σ p q N hN hMq,
    ← quotientExterior_eq_formula C σ q p N hN hMp] using H

end ArithCoh.Archimedean.ComplexPointInsertion.ActualQuotientExteriorSwap
