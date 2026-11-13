module

public import RequestProject.Archimedean.ThetaFamily.LocalAbelPrimitives

/-!
# Actual dual-valued local Abel lifts

On a subordinate chart disk the normalized integral primitive is linear in
an actual holomorphic differential. This follows from derivative uniqueness
and the proved zero value at the center, without a supplied linearity law.
The resulting map takes values in the algebraic complex dual of the actual
holomorphic-form space. Its scalar evaluations are the analytic primitives.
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
local notation "P" => holomorphicFormLocalPrimitive C σ hSmooth

local instance localDualAbelPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Additivity follows from the actual derivative and center normalization. -/
theorem holomorphicFormLocalPrimitive_add (ω η : Forms) (i : I)
    {c z : ℂ} {r : ℝ} (hr : 0 < r)
    (hB : ball c r ⊆ (φ i).target) (hz : z ∈ ball c r) :
    P (ω + η) i c z = P ω i c z + P η i c z := by
  have hf (x : ℂ) (hx : x ∈ ball c r) :
      HasDerivAt (P (ω + η) i c) (ω.val i x + η.val i x) x :=
    holomorphicFormLocalPrimitive_hasDerivAt C σ hSmooth (ω + η) i hB hx
  have hg (x : ℂ) (hx : x ∈ ball c r) :
      HasDerivAt (fun y => P ω i c y + P η i c y) (ω.val i x + η.val i x) x :=
    (holomorphicFormLocalPrimitive_hasDerivAt C σ hSmooth ω i hB hx).add
      (holomorphicFormLocalPrimitive_hasDerivAt C σ hSmooth η i hB hx)
  exact isOpen_ball.eqOn_of_deriv_eq (convex_ball c r).isPreconnected
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x hx).deriv.trans (hg x hx).deriv.symm)
    (mem_ball_self hr) (by simp) hz

/-- Complex homogeneity follows from the same normalized derivative law. -/
theorem holomorphicFormLocalPrimitive_smul (a : ℂ) (ω : Forms) (i : I)
    {c z : ℂ} {r : ℝ} (hr : 0 < r)
    (hB : ball c r ⊆ (φ i).target) (hz : z ∈ ball c r) :
    P (a • ω) i c z = a * P ω i c z := by
  have hf (x : ℂ) (hx : x ∈ ball c r) :
      HasDerivAt (P (a • ω) i c) (a * ω.val i x) x :=
    holomorphicFormLocalPrimitive_hasDerivAt C σ hSmooth (a • ω) i hB hx
  have hg (x : ℂ) (hx : x ∈ ball c r) :
      HasDerivAt (fun y => a * P ω i c y) (a * ω.val i x) x :=
    (holomorphicFormLocalPrimitive_hasDerivAt C σ hSmooth ω i hB hx).const_mul a
  exact isOpen_ball.eqOn_of_deriv_eq (convex_ball c r).isPreconnected
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x hx).deriv.trans (hg x hx).deriv.symm)
    (mem_ball_self hr) (by simp) hz

/-- The actual normalized local Abel lift, with values in the complex dual. -/
def localAbelDualLift (i : I) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hB : ball c r ⊆ (φ i).target) (z : ball c r) : Forms →ₗ[ℂ] ℂ where
  toFun ω := P ω i c z
  map_add' ω η := holomorphicFormLocalPrimitive_add C σ hSmooth ω η i hr hB z.property
  map_smul' a ω := holomorphicFormLocalPrimitive_smul C σ hSmooth a ω i hr hB z.property

@[simp] theorem localAbelDualLift_apply (i : I) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hB : ball c r ⊆ (φ i).target) (z : ball c r) (ω : Forms) :
    localAbelDualLift C σ hSmooth i hr hB z ω = P ω i c z := rfl

@[simp] theorem localAbelDualLift_center (i : I) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hB : ball c r ⊆ (φ i).target) :
    localAbelDualLift C σ hSmooth i hr hB ⟨c, mem_ball_self hr⟩ = 0 := by
  ext ω
  exact holomorphicFormLocalPrimitive_center C σ hSmooth ω i c

end ArithCoh.Archimedean.ThetaFamily
