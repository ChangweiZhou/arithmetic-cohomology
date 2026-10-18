module

public import RequestProject.Archimedean.ComplexFibreHolomorphicOneFormFinite
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The actual unit Dolbeault dimension for the Abel-period comparison

The existing smooth/weak Hodge and analytic Serre comparisons identify the
dimension of the original unit-line Dolbeault homology with that of the actual
unit-corrected holomorphic forms. The auxiliary partition, area and coefficient
metric are constructed here, and do not appear as assumptions of either result.
The final real dimension is that of the actual complex dual used by Abel periods.
No period-rank, injectivity or discreteness assertion is made here.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance abelDolbeaultDimensionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The original unit-line Dolbeault H1 is finite-dimensional, using the
constructed auxiliary partition and area and the genuine canonical unit metric. -/
theorem abelUnitDolbeaultH1_finiteDimensional :
    FiniteDimensional ℂ ((complexFibreLineDolbeaultComplex C σ hSmooth O).homology 1) := by
  let P := complexFibreCanonicalUnitPartition C σ hSmooth
  let A := complexFibreSmoothAreaDensityOfPartition C σ hSmooth O P
  exact complexFibreLineDolbeaultH1_finiteDimensional C σ hSmooth O P A
    (complexFibreCanonicalUnitMetric C σ hSmooth)

/-- The actual unit Dolbeault H1 and the complex dual of the actual holomorphic
forms have the same real dimension. The conjugate-linear Hodge correspondence
is used only through its existing proved complex-dimension equality. -/
theorem abelUnitDolbeaultH1_real_finrank_eq_dualForms :
    Module.finrank ℝ ((complexFibreLineDolbeaultComplex C σ hSmooth O).homology 1) =
      Module.finrank ℝ
        (ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ) := by
  let P := complexFibreCanonicalUnitPartition C σ hSmooth
  let A := complexFibreSmoothAreaDensityOfPartition C σ hSmooth O P
  let H := complexFibreCanonicalUnitMetric C σ hSmooth
  letI := abelUnitDolbeaultH1_finiteDimensional C σ hSmooth
  have hdim :
      Module.finrank ℂ ((complexFibreLineDolbeaultComplex C σ hSmooth O).homology 1) =
        Module.finrank ℂ (ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) := by
    change Module.finrank ℂ (ComplexFibreIntegratedH1 C σ hSmooth O P A H) = _
    exact (complexFibreComplementaryHolomorphic_finrank_eq_h1
      C σ hSmooth O P A H).symm.trans
        (complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).finrank_eq
  rw [finrank_real_of_complex, finrank_real_of_complex, Subspace.dual_finrank_eq, hdim]

end ArithCoh.Archimedean.ThetaFamily
