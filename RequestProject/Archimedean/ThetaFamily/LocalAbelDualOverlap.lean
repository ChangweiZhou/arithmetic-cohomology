module

public import RequestProject.Archimedean.ThetaFamily.LocalAbelDualLift

/-!
# Constant dual-vector changes of the actual local Abel lifts

The overlap vector is the difference of the two constructed lifts at one
point of the overlap piece. The scalar overlap law for every actual form
then proves the full equality of complex-linear functionals. The piece is
open and preconnected; the whole chart overlap need not be connected.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance localDualOverlapPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Every scalar evaluation of the local dual-valued lift has its actual
holomorphic primitive as an analytic extension to the chart disk. -/
theorem localAbelDualLift_evaluation_analytic (i : I) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hB : ball c r ⊆ (φ i).target) (ω : Forms) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball c r) ∧
      ∀ z : ball c r, localAbelDualLift C σ hSmooth i hr hB z ω = f z := by
  exact ⟨holomorphicFormLocalPrimitive C σ hSmooth ω i c,
    holomorphicFormLocalPrimitive_analyticOnNhd C σ hSmooth ω i hB,
    fun _ => rfl⟩

/-- The overlap constant is an actual vector in the dual, fixed by any
chosen overlap point; no vector-valued compatibility premise is supplied. -/
theorem localAbelDualLift_overlap_vector (i j : I)
    {ci cj : ℂ} {ri rj : ℝ} (hri : 0 < ri) (hrj : 0 < rj)
    (hi : ball ci ri ⊆ (φ i).target) (hj : ball cj rj ⊆ (φ j).target)
    (W : Set ℂ) (hW : IsOpen W) (hWc : IsPreconnected W)
    (hWi : W ⊆ ball ci ri)
    (hWT : W ⊆ ((φ i).symm.trans (φ j)).source)
    (hWj : MapsTo ((φ i).symm.trans (φ j)) W (ball cj rj))
    {z₀ : ℂ} (hz₀ : z₀ ∈ W) :
    ∀ z : W,
      localAbelDualLift C σ hSmooth i hri hi ⟨z, hWi z.property⟩ =
        localAbelDualLift C σ hSmooth j hrj hj
          ⟨((φ i).symm.trans (φ j)) z, hWj z.property⟩ +
        (localAbelDualLift C σ hSmooth i hri hi ⟨z₀, hWi hz₀⟩ -
          localAbelDualLift C σ hSmooth j hrj hj
            ⟨((φ i).symm.trans (φ j)) z₀, hWj hz₀⟩) := by
  intro z
  ext ω
  obtain ⟨a, ha⟩ := holomorphicFormLocalPrimitive_overlap_add_constant
    C σ hSmooth ω i j hi hj W hW hWc hWi hWT hWj
  change holomorphicFormLocalPrimitive C σ hSmooth ω i ci z =
    holomorphicFormLocalPrimitive C σ hSmooth ω j cj (((φ i).symm.trans (φ j)) z) +
      (holomorphicFormLocalPrimitive C σ hSmooth ω i ci z₀ -
        holomorphicFormLocalPrimitive C σ hSmooth ω j cj
          (((φ i).symm.trans (φ j)) z₀))
  rw [ha z z.property, ha z₀ hz₀]
  ring

/-- The constant dual vector does not depend on the overlap point used
in its construction, within the same preconnected overlap piece. -/
theorem localAbelDualLift_overlap_difference (i j : I)
    {ci cj : ℂ} {ri rj : ℝ} (hri : 0 < ri) (hrj : 0 < rj)
    (hi : ball ci ri ⊆ (φ i).target) (hj : ball cj rj ⊆ (φ j).target)
    (W : Set ℂ) (hW : IsOpen W) (hWc : IsPreconnected W)
    (hWi : W ⊆ ball ci ri)
    (hWT : W ⊆ ((φ i).symm.trans (φ j)).source)
    (hWj : MapsTo ((φ i).symm.trans (φ j)) W (ball cj rj))
    (z w : W) :
    localAbelDualLift C σ hSmooth i hri hi ⟨z, hWi z.property⟩ -
      localAbelDualLift C σ hSmooth j hrj hj
        ⟨((φ i).symm.trans (φ j)) z, hWj z.property⟩ =
    localAbelDualLift C σ hSmooth i hri hi ⟨w, hWi w.property⟩ -
      localAbelDualLift C σ hSmooth j hrj hj
        ⟨((φ i).symm.trans (φ j)) w, hWj w.property⟩ := by
  have h := localAbelDualLift_overlap_vector C σ hSmooth i j hri hrj
    hi hj W hW hWc hWi hWT hWj w.property z
  exact sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))

end ArithCoh.Archimedean.ThetaFamily
