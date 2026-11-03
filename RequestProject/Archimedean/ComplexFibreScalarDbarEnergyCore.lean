module

public import RequestProject.Archimedean.ComplexFibreScalarFormL2Completion

/-! Exact original-object declaration slice; the broad comparison remains in its original facade. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance complexFibreScalarEnergyCorePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance complexFibreScalarEnergyCorePointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance complexFibreScalarEnergyCorePointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- Literal scalar dbar energy, without a line metric or an area-density
factor in the degree-one integrand. -/
def complexFibreScalarDbarEnergy
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) : ℝ :=
  ∑ i : P.frames, ∫ z : ℂ,
    complexFibrePartitionChartWeight C σ hSmooth O P i z *
      Complex.normSq (complexFibreOriginalScalarFormCoefficient C σ hSmooth
        (complexFibreGlobalScalarDbar C σ hSmooth f) i.val z)

theorem complexFibreIntegratedScalarFormPairing_dbar_self
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreIntegratedScalarFormPairing C σ hSmooth P
        (complexFibreGlobalScalarDbar C σ hSmooth f)
        (complexFibreGlobalScalarDbar C σ hSmooth f) =
      (complexFibreScalarDbarEnergy C σ hSmooth P f : ℂ) := by
  unfold complexFibreIntegratedScalarFormPairing complexFibreScalarDbarEnergy
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd : complexFibreSupportedScalarFormPairingDensity C σ hSmooth P
      (complexFibreGlobalScalarDbar C σ hSmooth f)
      (complexFibreGlobalScalarDbar C σ hSmooth f) i =
      fun z => ((complexFibrePartitionChartWeight C σ hSmooth O P i z *
        Complex.normSq (complexFibreOriginalScalarFormCoefficient C σ hSmooth
          (complexFibreGlobalScalarDbar C σ hSmooth f) i.val z) : ℝ) : ℂ) := by
    funext z
    simp only [complexFibreSupportedScalarFormPairingDensity, Complex.ofReal_mul,
      Complex.normSq_eq_conj_mul_self, mul_assoc]
    rfl
  rw [hd]
  exact integral_complex_ofReal

/-- Unconditional smooth differential energy in the actual scalar form
completion, before imposing the second unbounded domain condition. -/
theorem complexFibreSmoothScalarDbar_norm_sq
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ‖complexFibreSmoothScalarFormToL2 C σ hSmooth P
        (complexFibreGlobalScalarDbar C σ hSmooth f)‖ ^ 2 =
      complexFibreScalarDbarEnergy C σ hSmooth P f := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), complexFibreSmoothScalarFormToL2_inner,
    complexFibreIntegratedScalarFormPairing_dbar_self]
  rfl

end ArithCoh.Archimedean
