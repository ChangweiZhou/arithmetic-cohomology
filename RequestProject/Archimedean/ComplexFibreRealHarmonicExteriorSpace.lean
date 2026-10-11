module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacianLinear

set_option autoImplicit false

/-! The actual real vector space of original globally smooth scalars which
are harmonic on the closed exterior of an inner coordinate disk. This is
the geometric carrier for the continuation graph, not a supplied Q-model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance realHarmonicExteriorSpaceTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- Pointwise reality and the genuine original differential equation define
a real submodule, using the derived linearity of the actual smooth T*T action. -/
def complexFibreRealHarmonicExteriorSpace
    (j : ComplexFibreLineFrameChartIndex C σ O) (a : ℝ) :
    Submodule ℝ (complexFibreSmoothScalarSubmodule C σ hSmooth) where
  carrier := {f | (∀ p, (f.val p).im = 0) ∧
    ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.ball (0 : ℂ) (Real.exp a) →
        (complexFibreSmoothScalarLaplacianLinearMap C σ hSmooth P A f).val p = 0}
  zero_mem' := by
    constructor
    · intro p; rfl
    · intro p hp
      rw [map_zero]
      rfl
  add_mem' := by
    intro f g hf hg
    constructor
    · intro p
      change (f.val p + g.val p).im = 0
      simp only [Complex.add_im, hf.1 p, hg.1 p, add_zero]
    · intro p hp
      rw [map_add]
      change _ + _ = (0 : ℂ)
      rw [hf.2 p hp, hg.2 p hp, add_zero]
  smul_mem' := by
    intro r f hf
    constructor
    · intro p
      change (r • f.val p).im = 0
      rw [Complex.smul_im, hf.1 p, smul_zero]
    · intro p hp
      change (((complexFibreSmoothScalarLaplacianLinearMap C σ hSmooth P A).restrictScalars ℝ)
        (r • f)).val p = 0
      rw [map_smul]
      change r • (complexFibreSmoothScalarLaplacianLinearMap C σ hSmooth P A f).val p = (0 : ℂ)
      rw [hf.2 p hp, smul_zero]

/-- Membership records the literal real values and original harmonicity. -/
theorem mem_complexFibreRealHarmonicExteriorSpace
    (j : ComplexFibreLineFrameChartIndex C σ O) (a : ℝ)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    f ∈ complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j a ↔
      (∀ p, (f.val p).im = 0) ∧
      ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.ball (0 : ℂ) (Real.exp a) →
          (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0 := Iff.rfl

end ArithCoh.Archimedean
end
