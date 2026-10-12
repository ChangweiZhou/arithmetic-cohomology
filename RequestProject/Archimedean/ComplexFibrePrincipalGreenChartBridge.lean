module

public import RequestProject.Archimedean.ComplexFibrePrincipalChartKaehlerEvaluation
public import RequestProject.Archimedean.ComplexFibreCanonicalUnitMetric

/-!
# The original principal-chart inverse and the original Green chart

The smaller affine point carrier is compared with the actual global point
carrier by its literal scheme inclusion. The equality is proved on the
principal target from the original restriction inverse theorem. In particular,
it is not a supplied identification of the Cartier and Green charts.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
open ArithCoh.Archimedean.AffineSchemePoint

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance principalGreenChartPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The two affine inclusions compose to the literal original global point. -/
theorem complexFibreAffinePoint_toGlobal_mapOfLE
    {U W : (complexFibre C σ).Opens} (i : W ≤ U)
    (r : ComplexFibreAffinePoint C σ W) :
    ComplexFibreAffinePoint.toComplexRationalPoint C σ U
      (mapOfLE (complexFibreMap C σ) i r) =
        ComplexFibreAffinePoint.toComplexRationalPoint C σ W r := by
  apply Subtype.ext
  exact mapOfLE_comp_ι (complexFibreMap C σ) i r

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (q : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth q).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth q)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
  (complexFibreCanonicalUnitFrameChart C σ q)
local notation "ψ" => complexFibrePrincipalChart C σ hSmooth q W i a hW r

/-- Algebraic membership of the original pole in W supplies membership in
the principal target; no additional analytic-domain assumption is needed. -/
theorem complexFibrePrincipalChart_green_pole_mem_target
    (hqW : q.val default ∈ W) : (φ) q ∈ (ψ).target := by
  let l := complexRationalPointLift C σ W q hqW
  have hl : mapOfLE (complexFibreMap C σ) i l =
      (complexFibreChosenChart C σ hSmooth q).center := by
    apply ComplexFibreAffinePoint.toComplexRationalPoint_injective C σ
      (complexFibreChosenChart C σ hSmooth q).affineOpen
    rw [complexFibreAffinePoint_toGlobal_mapOfLE C σ i l,
      (complexFibreChosenChart C σ hSmooth q).anchor]
    exact complexRationalPointLift_inclusion C σ W q hqW
  have hs : l ∈ (ψ).source := by
    refine ⟨by trivial, ?_⟩
    change mapOfLE (complexFibreMap C σ) i l ∈
      (complexFibreChosenChart C σ hSmooth q).chart.source
    rw [hl]
    exact (complexFibreChosenChart C σ hSmooth q).mem_source
  have hc : (ψ) l = (φ) q := by
    change (complexFibreChosenChart C σ hSmooth q).chart
      (mapOfLE (complexFibreMap C σ) i l) = complexFibreGlobalChartAt C σ hSmooth q q
    rw [hl, (complexFibreChosenChart C σ hSmooth q).map_center,
      complexFibreGlobalChartAt_center]
  exact hc ▸ (ψ).map_source hs

/-- The principal target is an actual subset of the Green chart target. -/
theorem complexFibrePrincipalChart_target_subset_green :
    (ψ).target ⊆ (φ).target := by
  intro z hz
  exact ⟨hz.1, by trivial⟩

/-- Different point carriers yield the same original point after the actual
open inclusion. This is the precise bridge used by the Cartier Green weight. -/
theorem complexFibrePrincipalChart_symm_toGlobal_eq_green
    (z : ℂ) (hz : z ∈ (ψ).target) :
    ComplexFibreAffinePoint.toComplexRationalPoint C σ W ((ψ).symm z) =
      (φ).symm z := by
  change ComplexFibreAffinePoint.toComplexRationalPoint C σ W ((ψ).symm z) =
    ComplexFibreAffinePoint.toComplexRationalPoint C σ
      (complexFibreChosenChart C σ hSmooth q).affineOpen
      ((complexFibreChosenChart C σ hSmooth q).chart.symm z)
  rw [← complexFibreAffinePoint_toGlobal_mapOfLE C σ i ((ψ).symm z)]
  exact congrArg
    (ComplexFibreAffinePoint.toComplexRationalPoint C σ
      (complexFibreChosenChart C σ hSmooth q).affineOpen)
    (mapOfLE_restrictChart_symm (complexFibreMap C σ) i
      (isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
        (complexFibreChosenChart C σ hSmooth q).isAffineOpen a i hW)
      r (complexFibreChosenChart C σ hSmooth q).chart hz)

/-- The principal inverse at the original Green pole is the original point,
not a newly selected affine or analytic point. -/
theorem complexFibrePrincipalChart_symm_toGlobal_pole
    (hz : (φ) q ∈ (ψ).target) :
    ComplexFibreAffinePoint.toComplexRationalPoint C σ W ((ψ).symm ((φ) q)) = q := by
  rw [complexFibrePrincipalChart_symm_toGlobal_eq_green C σ hSmooth q W i a hW r _ hz]
  exact (φ).left_inv (complexFibreLineFrameChart_mem_source C σ hSmooth O
    (complexFibreCanonicalUnitFrameChart C σ q))

/-- At the pole, evaluation is exactly evaluation at the genuine lift of q
into W. Thus the principal evaluation kernel is the original point ideal. -/
theorem complexFibrePrincipalChartEvaluationAlgHom_green_pole
    (hz : (φ) q ∈ (ψ).target) (hqW : q.val default ∈ W)
    (t : ComplexFibreOpenSectionRing C σ W) :
    complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth q W i a hW r ((φ) q) t =
      sectionEvaluation (complexFibreMap C σ) (complexRationalPointLift C σ W q hqW) t := by
  rw [complexFibrePrincipalChartEvaluationAlgHom_apply]
  have hp : (ψ).symm ((φ) q) = complexRationalPointLift C σ W q hqW :=
    (complexRationalPointLift_eq C σ W q hqW ((ψ).symm ((φ) q))
      (complexFibrePrincipalChart_symm_toGlobal_pole C σ hSmooth q W i a hW r hz)).symm
  rw [hp]

end ArithCoh.Archimedean
