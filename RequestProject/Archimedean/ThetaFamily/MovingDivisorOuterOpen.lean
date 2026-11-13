import RequestProject.Archimedean.ThetaFamily.MovingDivisorOuterPotential

/-!
# The original moving-divisor outer open

The outer open is the complement
of the inverse-chart image of the closed half-radius disk. It excludes both
the fixed and the moving point. Only the original cutoff is packaged as a
compact chart test; its physical compact support controls the zero extension.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Metric TopologicalSpace
open ArithCoh.Curves
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.ThetaFamily

open ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local instance outerOpenPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "i" => complexFibreCanonicalUnitFrameChart C σ p
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

/-- The original closed inner disk, as a physical subset of the curve. -/
def movingDivisorInnerCompact (r : ℝ) : Set (ComplexRationalPoint C σ) :=
  (φ i).symm '' closedBall (0 : ℂ) (r / 2)

theorem movingDivisorInnerCompact_isCompact (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target) :
    IsCompact (movingDivisorInnerCompact C σ hSmooth p r) := by
  apply (isCompact_closedBall (0 : ℂ) (r / 2)).image_of_continuousOn
  apply (φ i).continuousOn_symm.mono
  exact (movingDivisorCutoff_half_closedBall_subset r hr).trans
    (chosenMovingDisk C σ hSmooth p r hr hsub).subordinate

/-- The actual global complement used by the outer logarithmic potential. -/
def movingDivisorOuterOpen (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target) :
    ComplexFibreAnalyticOpen C σ := by
  letI := complexRationalPoint_t2Space C σ
  exact ⟨(movingDivisorInnerCompact C σ hSmooth p r)ᶜ,
    (movingDivisorInnerCompact_isCompact C σ hSmooth p r hr hsub).isClosed.isOpen_compl⟩

/-- On the genuine chosen chart, membership means exactly strict half-radius
separation. No logarithmic singularity lies in this receiving chart region. -/
theorem movingDivisorOuterOpen_mem_symm_iff (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    {z : ℂ} (hz : z ∈ (φ i).target) :
    (φ i).symm z ∈ movingDivisorOuterOpen C σ hSmooth p r hr hsub ↔ r / 2 < ‖z‖ := by
  change (φ i).symm z ∉ (φ i).symm '' closedBall (0 : ℂ) (r / 2) ↔ _
  constructor
  · intro h
    apply lt_of_not_ge
    intro hle
    exact h ⟨z, by simpa only [mem_closedBall, dist_zero_right] using hle, rfl⟩
  · intro h ⟨w, hw, he⟩
    have hwt : w ∈ (φ i).target :=
      (chosenMovingDisk C σ hSmooth p r hr hsub).subordinate
        (movingDivisorCutoff_half_closedBall_subset r hr hw)
    have hwz : w = z := by
      have he' := congrArg (φ i) he
      simpa only [(φ i).right_inv hwt, (φ i).right_inv hz] using he'
    have hle : ‖z‖ ≤ r / 2 := by
      simpa only [hwz, mem_closedBall, dist_zero_right] using hw
    exact (not_le_of_gt h) hle

/-- Every allowed moving coordinate, including zero, is excluded. -/
theorem movingDivisorOuterOpen_not_mem_movingPoint (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    {q : ℂ} (hq : ‖q‖ < r / 4) :
    (chosenMovingDisk C σ hSmooth p r hr hsub).movingPoint C σ hSmooth q ∉
      movingDivisorOuterOpen C σ hSmooth p r hr hsub := by
  change ¬ ((φ i).symm q ∉ (φ i).symm '' closedBall (0 : ℂ) (r / 2))
  exact fun h => h ⟨q, by
    simp only [mem_closedBall, dist_zero_right]
    linarith, rfl⟩

/-- Only the original cutoff, not the logarithmic product, is a compact test
on the complete original chart target. -/
def movingDivisorChartCutoff (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth O i, ℂ) :=
  ⟨movingDivisorCutoff r hr, (movingDivisorCutoff r hr).contDiff,
    (movingDivisorCutoff r hr).hasCompactSupport, fun _ hz =>
      (chosenMovingDisk C σ hSmooth p r hr hsub).subordinate
        ((movingDivisorCutoff r hr).tsupport_subset hz)⟩

/-- Outside this compact set the outer potential is glued to zero. -/
def movingDivisorOutsideCutoff (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target) :
    ComplexFibreAnalyticOpen C σ := by
  letI := complexRationalPoint_t2Space C σ
  exact ⟨(complexFibreGlobalChartTestCompact C σ hSmooth O i
      (movingDivisorChartCutoff C σ hSmooth p r hr hsub))ᶜ,
    (complexFibreGlobalChartTestCompact_isCompact C σ hSmooth O i
      (movingDivisorChartCutoff C σ hSmooth p r hr hsub)).isClosed.isOpen_compl⟩

/-- The receiving outer open is covered by its chart part and by the
complement of the original cutoff's physical compact support. -/
def movingDivisorOuterCover (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target) :
    Bool → ComplexFibreAnalyticOpen C σ
  | false => movingDivisorOuterOpen C σ hSmooth p r hr hsub ⊓
      complexFibreGlobalChartTestOpen C σ hSmooth O i
  | true => movingDivisorOuterOpen C σ hSmooth p r hr hsub ⊓
      movingDivisorOutsideCutoff C σ hSmooth p r hr hsub

theorem movingDivisorOuterCover_covers (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target) :
    movingDivisorOuterOpen C σ hSmooth p r hr hsub ≤
      iSup (movingDivisorOuterCover C σ hSmooth p r hr hsub) := by
  intro x hx
  apply Opens.mem_iSup.mpr
  by_cases hs : x ∈ complexFibreGlobalChartTestCompact C σ hSmooth O i
      (movingDivisorChartCutoff C σ hSmooth p r hr hsub)
  · exact ⟨false, hx, complexFibreGlobalChartTestCompact_subset C σ hSmooth O i
      (movingDivisorChartCutoff C σ hSmooth p r hr hsub) hs⟩
  · exact ⟨true, hx, hs⟩

end ArithCoh.Archimedean.ThetaFamily
