module

public import RequestProject.Archimedean.ThetaFamily.AbelRealPrimitiveLocal
public import RequestProject.Archimedean.ThetaFamily.RealPartMaximum

/-!
# Compact maximum propagation for the actual real primitive

At a maximum, its genuine chart formula transfers the maximum to the real
part of the constructed holomorphic primitive. The complex maximum principle
makes the maximum locus open. It is also closed by the proved continuity;
connectedness and actual projective compactness force the primitive constant.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance abelRealMaximumPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable [ConnectedSpace (ComplexRationalPoint C σ)]

theorem abelRealPrimitive_chart_isMaxOn (p : ComplexRationalPoint C σ)
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)
    (hperiod : ∀ γ : Path p p, (abelPathIntegral C σ hSmooth γ ω).re = 0)
    {q₀ : ComplexRationalPoint C σ}
    (hmax : ∀ q, abelRealPrimitive C σ hSmooth p ω q ≤ abelRealPrimitive C σ hSmooth p ω q₀)
    (D : AbelChartDisk C σ hSmooth) (hq₀ : q₀ ∈ D.domain C σ hSmooth) :
    IsMaxOn (fun z => (holomorphicFormLocalPrimitive C σ hSmooth ω D.chart D.center z).re)
      (ball D.center D.radius) ((φ D.chart) q₀) := by
  intro z hz
  have hq : (φ D.chart).symm z ∈ D.domain C σ hSmooth := by
    rw [← D.image_ball_eq_domain C σ hSmooth]
    exact mem_image_of_mem _ hz
  have hf := abelRealPrimitive_local_formula C σ hSmooth p ω hperiod D hq₀ hq
  simp only [(φ D.chart).right_inv (D.subordinate hz), Complex.sub_re] at hf
  have hm := hmax ((φ D.chart).symm z)
  change (holomorphicFormLocalPrimitive C σ hSmooth ω D.chart D.center z).re ≤
    (holomorphicFormLocalPrimitive C σ hSmooth ω D.chart D.center ((φ D.chart) q₀)).re
  linarith only [hf, hm]

/-- The actual maximum locus contains each whole Abel disk around a maximum. -/
theorem abelRealPrimitive_eq_on_disk_of_max (p : ComplexRationalPoint C σ)
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)
    (hperiod : ∀ γ : Path p p, (abelPathIntegral C σ hSmooth γ ω).re = 0)
    {q₀ : ComplexRationalPoint C σ}
    (hmax : ∀ q, abelRealPrimitive C σ hSmooth p ω q ≤ abelRealPrimitive C σ hSmooth p ω q₀)
    (D : AbelChartDisk C σ hSmooth) (hq₀ : q₀ ∈ D.domain C σ hSmooth) :
    ∀ q ∈ D.domain C σ hSmooth,
      abelRealPrimitive C σ hSmooth p ω q = abelRealPrimitive C σ hSmooth p ω q₀ := by
  have he := realPart_eqOn_of_isMaxOn
    (holomorphicFormLocalPrimitive_analyticOnNhd C σ hSmooth ω D.chart D.subordinate).differentiableOn
    hq₀.2 (abelRealPrimitive_chart_isMaxOn C σ hSmooth p ω hperiod hmax D hq₀)
  intro q hq
  have hf := abelRealPrimitive_local_formula C σ hSmooth p ω hperiod D hq₀ hq
  rw [Complex.sub_re, he _ hq.2, sub_self, add_zero] at hf
  exact hf

/-- Compactness and connectedness make the constructed real primitive constant. -/
theorem abelRealPrimitive_eq_base (p : ComplexRationalPoint C σ)
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)
    (hperiod : ∀ γ : Path p p, (abelPathIntegral C σ hSmooth γ ω).re = 0)
    (q : ComplexRationalPoint C σ) :
    abelRealPrimitive C σ hSmooth p ω q = abelRealPrimitive C σ hSmooth p ω p := by
  let u := abelRealPrimitive C σ hSmooth p ω
  have hc : Continuous u := abelRealPrimitive_continuous C σ hSmooth p ω hperiod
  obtain ⟨x, _, hx⟩ := (complexRationalPoint_isCompact_univ C σ).exists_isMaxOn
    ⟨p, mem_univ p⟩ hc.continuousOn
  have hmax : ∀ y, u y ≤ u x := fun y => hx (mem_univ y)
  have hclosed : IsClosed {y | u y = u x} := isClosed_eq hc continuous_const
  have hopen : IsOpen {y | u y = u x} := by
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    obtain ⟨D, hyD⟩ := exists_abelChartDisk_at C σ hSmooth y
    refine ⟨D.domain C σ hSmooth, ?_, D.isOpen_domain C σ hSmooth, hyD⟩
    intro z hz
    have hmy : ∀ w, u w ≤ u y := fun w => (hmax w).trans_eq hy.symm
    exact (abelRealPrimitive_eq_on_disk_of_max C σ hSmooth p ω hperiod hmy D hyD z hz).trans hy
  have hall : {y | u y = u x} = univ :=
    (show IsClopen {y | u y = u x} from ⟨hclosed, hopen⟩).eq_univ ⟨x, rfl⟩
  have hq : u q = u x := by change q ∈ {y | u y = u x}; rw [hall]; trivial
  have hp : u p = u x := by change p ∈ {y | u y = u x}; rw [hall]; trivial
  exact hq.trans hp.symm

@[simp] theorem abelRealPrimitive_eq_zero (p : ComplexRationalPoint C σ)
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)
    (hperiod : ∀ γ : Path p p, (abelPathIntegral C σ hSmooth γ ω).re = 0)
    (q : ComplexRationalPoint C σ) : abelRealPrimitive C σ hSmooth p ω q = 0 := by
  rw [abelRealPrimitive_eq_base C σ hSmooth p ω hperiod q,
    abelRealPrimitive_base C σ hSmooth p ω hperiod]

end ArithCoh.Archimedean.ThetaFamily
