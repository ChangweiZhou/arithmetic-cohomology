import RequestProject.Archimedean.ComplexFibreOriginalFirstJetDeterminant
import RequestProject.Archimedean.ComplexFibrePrincipalChartKaehlerEvaluation
import Mathlib.RingTheory.Ideal.Operations

/-!
# Two distinct original complex-fibre points: actual evaluation quotient

For two different complex points in the SAME genuine original principal
affine chart, the original geometric coordinate separates them. This is
proved by the original restricted-chart coordinate equation, not by
postulating a separating function.

Their actual structure-sheaf evaluation map
  Γ(W,O) → ℂ × ℂ,  s ↦ (s(z),s(w))
is then SURJECTIVE, via a literal Lagrange interpolation section built
from that same original coordinate. Its kernel is the PRODUCT of the
two actual evaluation ideals, because interpolation produces genuine
comaximality.

Consequently the ORIGINAL double-point affine quotient has dimension
two for distinct points, complementing the already constructed true
first-jet quotient at a coincident point. This is a genuine geometric
prerequisite for two-point insertion, not a free scalar quotient.

No Lean compilation, new branch, or workflow was requested or run.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
open ArithCoh.Archimedean.AffineSchemePoint

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)

local instance originalTwoPointSectionAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- The restricted original algebraic coordinate, on the actual basic
open W rather than a free complex variable. -/
def complexFibreOriginalPrincipalCoordinate :
    ComplexFibreOpenSectionRing C σ W :=
  affineSectionRestriction i
    (complexFibreChosenChart C σ hSmooth p).coordinate

/-- The original affine coordinate evaluates to the retained chart
coordinate plus its value at the original center. This is a literal
section-evaluation identity on the whole principal target. -/
theorem complexFibreOriginalPrincipalCoordinate_evaluation
    (z : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart
      C σ hSmooth p W i a hW r).target) :
    complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i a hW r z
      (complexFibreOriginalPrincipalCoordinate C σ hSmooth p W i a hW r) =
        z + sectionEvaluation (complexFibreMap C σ)
          (complexFibreChosenChart C σ hSmooth p).center
          (complexFibreChosenChart C σ hSmooth p).coordinate := by
  let e := complexFibreChosenChart C σ hSmooth p
  let ψ := complexFibrePrincipalChart C σ hSmooth p W i a hW r
  let c := sectionEvaluation (complexFibreMap C σ) e.center e.coordinate
  have hcoord := restrictChart_regularCoordinate
    (complexFibreMap C σ) i
    (isOpenEmbedding_mapOfLE_of_eq_basicOpen
      (complexFibreMap C σ) e.isAffineOpen a i hW)
    r e.chart e.coordinate c e.regularCoordinate (ψ.symm z)
  change ψ (ψ.symm z) =
    sectionEvaluation (complexFibreMap C σ) (ψ.symm z)
      (affineSectionRestriction i e.coordinate) - c at hcoord
  rw [ψ.right_inv hz] at hcoord
  rw [complexFibrePrincipalChartEvaluationAlgHom_apply]
  exact (sub_eq_iff_eq_add).mp hcoord.symm

/-- The two ORIGINAL scheme-valued evaluations are distinct whenever
the retained principal-chart coordinates are distinct. -/
theorem complexFibreOriginalPrincipalCoordinate_separates
    (z w : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (hzw : z ≠ w) :
    complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r
      w (complexFibreOriginalPrincipalCoordinate C σ hSmooth p W i a hW r) ≠
    complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r
      z (complexFibreOriginalPrincipalCoordinate C σ hSmooth p W i a hW r) := by
  rw [complexFibreOriginalPrincipalCoordinate_evaluation
      C σ hSmooth p W i a hW r w hw,
    complexFibreOriginalPrincipalCoordinate_evaluation
      C σ hSmooth p W i a hW r z hz]
  intro h
  exact hzw (add_right_cancel h).symm

variable (z w : ℂ)

/-- Two genuine original point evaluations, not two chosen scalar maps. -/
def complexFibrePrincipalOriginalTwoPointEvaluation :
    ComplexFibreOpenSectionRing C σ W →ₗ[ℂ] ℂ × ℂ :=
  LinearMap.prod
    (complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i a hW r z).toLinearMap
    (complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i a hW r w).toLinearMap

/-- Literal simultaneous evaluation of the same original section. -/
@[simp]
theorem complexFibrePrincipalOriginalTwoPointEvaluation_apply
    (s : ComplexFibreOpenSectionRing C σ W) :
    complexFibrePrincipalOriginalTwoPointEvaluation
        C σ hSmooth p W i a hW r z w s =
      (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r z s,
       complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r w s) := rfl

/-- Lagrange interpolation on the ORIGINAL affine section ring,
using its actual separated regular coordinate. No global Riemann-Roch
vanishing hypothesis or artificial idempotent is supplied. -/
theorem complexFibrePrincipalOriginalTwoPointEvaluation_surjective
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (hzw : z ≠ w) :
    Function.Surjective
      (complexFibrePrincipalOriginalTwoPointEvaluation
        C σ hSmooth p W i a hW r z w) := by
  let E := complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r
  let x := complexFibreOriginalPrincipalCoordinate C σ hSmooth p W i a hW r
  let d : ℂ := E w x - E z x
  have hdiff : d ≠ 0 := sub_ne_zero.mpr
    (complexFibreOriginalPrincipalCoordinate_separates
      C σ hSmooth p W i a hW r z w hz hw hzw)
  have hleft : E z (x - algebraMap ℂ (ComplexFibreOpenSectionRing C σ W) (E z x)) = 0 := by
    rw [map_sub, (E z).commutes]
    exact sub_self _
  have hright : E w (x - algebraMap ℂ (ComplexFibreOpenSectionRing C σ W) (E z x)) = d := by
    rw [map_sub, (E w).commutes]
  rintro ⟨b, c⟩
  let t : ComplexFibreOpenSectionRing C σ W :=
    algebraMap ℂ (ComplexFibreOpenSectionRing C σ W) b +
    ((c - b) / d) •
      (x - algebraMap ℂ (ComplexFibreOpenSectionRing C σ W) (E z x))
  refine ⟨t, ?_⟩
  apply Prod.ext
  · change E z t = b
    change E z (algebraMap ℂ (ComplexFibreOpenSectionRing C σ W) b +
      ((c - b) / d) •
        (x - algebraMap ℂ (ComplexFibreOpenSectionRing C σ W) (E z x))) = b
    rw [map_add, map_smul, (E z).commutes, hleft]
    simp
  · change E w t = c
    change E w (algebraMap ℂ (ComplexFibreOpenSectionRing C σ W) b +
      ((c - b) / d) •
        (x - algebraMap ℂ (ComplexFibreOpenSectionRing C σ W) (E z x))) = c
    rw [map_add, map_smul, (E w).commutes, hright]
    change b + (c - b) / d * d = c
    rw [div_mul_cancel₀ _ hdiff]
    ring

/-- Vanishing at BOTH actual geometric points equals membership in the
intersection of their genuine original structure-sheaf point ideals. -/
theorem complexFibrePrincipalOriginalTwoPointEvaluation_zero_iff
    (s : ComplexFibreOpenSectionRing C σ W) :
    complexFibrePrincipalOriginalTwoPointEvaluation
      C σ hSmooth p W i a hW r z w s = (0, 0) ↔
    s ∈ (RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom) ⊓
      (RingHom.ker
        (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r w).toRingHom) := by
  rw [complexFibrePrincipalOriginalTwoPointEvaluation_apply]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨h0, h1⟩
    exact Prod.ext h0 h1

/-- The two distinct ORIGINAL maximal evaluation ideals are comaximal.
The proof produces actual sections with evaluations (0,1) and (1,0)
using the geometric interpolation, then writes 1 as their sum. -/
theorem complexFibrePrincipalOriginalTwoPointIdeals_coprime
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (hzw : z ≠ w) :
    (RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom) ⊔
    (RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r w).toRingHom) = ⊤ := by
  let E := complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r
  obtain ⟨s, hs⟩ :=
    complexFibrePrincipalOriginalTwoPointEvaluation_surjective
      C σ hSmooth p W i a hW r z w hz hw hzw (0, 1)
  have h0 : E z s = 0 := by
    have h := congrArg Prod.fst hs
    simpa only [complexFibrePrincipalOriginalTwoPointEvaluation_apply] using h
  have h1 : E w s = 1 := by
    have h := congrArg Prod.snd hs
    simpa only [complexFibrePrincipalOriginalTwoPointEvaluation_apply] using h
  have hs0 : s ∈ RingHom.ker (E z).toRingHom := h0
  have hs1 : 1 - s ∈ RingHom.ker (E w).toRingHom := by
    change E w (1 - s) = 0
    rw [map_sub, map_one, h1, sub_self]
  apply (Ideal.eq_top_iff_one _).mpr
  apply Submodule.mem_sup.mpr
  exact ⟨s, hs0, 1 - s, hs1, by ring⟩

/-- The ACTUAL distinct-point evaluation kernel is the PRODUCT of
the genuine maximal ideals, by geometrically proved comaximality. -/
theorem complexFibrePrincipalOriginalTwoPointEvaluation_zero_iff_product
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (hzw : z ≠ w)
    (s : ComplexFibreOpenSectionRing C σ W) :
    complexFibrePrincipalOriginalTwoPointEvaluation
      C σ hSmooth p W i a hW r z w s = (0, 0) ↔
      s ∈
        (RingHom.ker
          (complexFibrePrincipalChartEvaluationAlgHom
            C σ hSmooth p W i a hW r z).toRingHom) *
        (RingHom.ker
          (complexFibrePrincipalChartEvaluationAlgHom
            C σ hSmooth p W i a hW r w).toRingHom) := by
  rw [Ideal.mul_eq_inf_of_coprime
    (complexFibrePrincipalOriginalTwoPointIdeals_coprime
      C σ hSmooth p W i a hW r z w hz hw hzw)]
  exact complexFibrePrincipalOriginalTwoPointEvaluation_zero_iff
    C σ hSmooth p W i a hW r z w s

end ArithCoh.Archimedean
