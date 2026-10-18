module

public import RequestProject.Archimedean.ComplexFibreUnitCorrectedHolomorphicForms
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Local Abel primitives of the actual holomorphic differentials

The primitive is the existing complex wedge integral of the actual corrected
chart coefficient. Its derivative and analyticity follow on each chart disk.
On an open preconnected overlap piece the two primitives differ by a constant,
using the already proved differential transition law of the original curve.

These local analytic functions are inputs to the subsequent Abel construction.
No primitive witness is supplied as a premise. No period lattice, global Abel
map, or Picard realization is asserted here.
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

local instance localAbelPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The actual chart coefficient integrated by the existing complex wedge integral. -/
def holomorphicFormLocalPrimitive (ω : Forms) (i : I) (c z : ℂ) : ℂ :=
  Complex.wedgeIntegral c z (ω.val i)

/-- The primitive has its literal zero normalization at the chosen center. -/
@[simp] theorem holomorphicFormLocalPrimitive_center (ω : Forms) (i : I) (c : ℂ) :
    holomorphicFormLocalPrimitive C σ hSmooth ω i c c = 0 := by
  simp [holomorphicFormLocalPrimitive, Complex.wedgeIntegral]

/-- The primitive differentiates to the original differential coefficient,
without any supplied exactness or primitive witness. -/
theorem holomorphicFormLocalPrimitive_hasDerivAt (ω : Forms) (i : I)
    {c z : ℂ} {r : ℝ} (hB : ball c r ⊆ (φ i).target) (hz : z ∈ ball c r) :
    HasDerivAt (holomorphicFormLocalPrimitive C σ hSmooth ω i c) (ω.val i z) z := by
  have hd : DifferentiableOn ℂ (ω.val i) (ball c r) :=
    (ω.property.1 i).differentiableOn.mono hB
  exact hd.isConservativeOn.hasDerivAt_wedgeIntegral hd.continuousOn hz

/-- The actual integral primitive is holomorphic on every subordinate disk. -/
theorem holomorphicFormLocalPrimitive_analyticOnNhd (ω : Forms) (i : I)
    {c : ℂ} {r : ℝ} (hB : ball c r ⊆ (φ i).target) :
    AnalyticOnNhd ℂ (holomorphicFormLocalPrimitive C σ hSmooth ω i c) (ball c r) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  exact (holomorphicFormLocalPrimitive_hasDerivAt C σ hSmooth ω i hB hz).differentiableAt.differentiableWithinAt

/-- Every point of an actual chart has a subordinate disk carrying the
constructed normalized analytic primitive. -/
theorem holomorphicFormLocalPrimitive_exists_disk (ω : Forms) (i : I)
    {c : ℂ} (hc : c ∈ (φ i).target) :
    ∃ r : ℝ, 0 < r ∧ ball c r ⊆ (φ i).target ∧
      AnalyticOnNhd ℂ (holomorphicFormLocalPrimitive C σ hSmooth ω i c) (ball c r) ∧
      ∀ z ∈ ball c r,
        HasDerivAt (holomorphicFormLocalPrimitive C σ hSmooth ω i c) (ω.val i z) z := by
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp (φ i).open_target c hc
  exact ⟨r, hr, hB, holomorphicFormLocalPrimitive_analyticOnNhd C σ hSmooth ω i hB,
    fun z hz => holomorphicFormLocalPrimitive_hasDerivAt C σ hSmooth ω i hB hz⟩

/-- On each open preconnected overlap piece, the actual local primitives
differ by a constant after the original holomorphic coordinate transition.
The whole overlap need not be connected. -/
theorem holomorphicFormLocalPrimitive_overlap_add_constant (ω : Forms) (i j : I)
    {ci cj : ℂ} {ri rj : ℝ}
    (hi : ball ci ri ⊆ (φ i).target) (hj : ball cj rj ⊆ (φ j).target)
    (W : Set ℂ) (hW : IsOpen W) (hWc : IsPreconnected W)
    (hWi : W ⊆ ball ci ri)
    (hWT : W ⊆ ((φ i).symm.trans (φ j)).source)
    (hWj : MapsTo ((φ i).symm.trans (φ j)) W (ball cj rj)) :
    ∃ a : ℂ, ∀ z ∈ W,
      holomorphicFormLocalPrimitive C σ hSmooth ω i ci z =
        holomorphicFormLocalPrimitive C σ hSmooth ω j cj
          (((φ i).symm.trans (φ j)) z) + a := by
  let T := (φ i).symm.trans (φ j)
  let Pi := holomorphicFormLocalPrimitive C σ hSmooth ω i ci
  let Pj := holomorphicFormLocalPrimitive C σ hSmooth ω j cj
  have hT : AnalyticOnNhd ℂ T T.source :=
    complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O i j
  have hPi (z : ℂ) (hz : z ∈ W) : HasDerivAt Pi (ω.val i z) z :=
    holomorphicFormLocalPrimitive_hasDerivAt C σ hSmooth ω i hi (hWi hz)
  have hPjT (z : ℂ) (hz : z ∈ W) :
      HasDerivAt (Pj ∘ T) (ω.val i z) z := by
    have hp := (holomorphicFormLocalPrimitive_hasDerivAt C σ hSmooth ω j hj (hWj hz)).comp z
      ((hT z (hWT hz)).differentiableAt.hasDerivAt)
    rw [← ω.property.2.1 i j z (hWT hz)] at hp
    exact hp
  have hPiDiff : DifferentiableOn ℂ Pi W := fun z hz =>
    (hPi z hz).differentiableAt.differentiableWithinAt
  have hPjDiff : DifferentiableOn ℂ (Pj ∘ T) W := fun z hz =>
    (hPjT z hz).differentiableAt.differentiableWithinAt
  obtain ⟨a, ha⟩ := hW.exists_eq_add_of_deriv_eq hWc hPiDiff hPjDiff
    (fun z hz => (hPi z hz).deriv.trans (hPjT z hz).deriv.symm)
  exact ⟨a, fun z hz => ha hz⟩

end ArithCoh.Archimedean.ThetaFamily
