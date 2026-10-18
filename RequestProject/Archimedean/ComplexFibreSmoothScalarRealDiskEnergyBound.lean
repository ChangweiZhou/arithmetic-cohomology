module

public import RequestProject.Archimedean.ComplexFibreScalarRealDiskIntegrals
public import RequestProject.Archimedean.ComplexFibreScalarFormExteriorEnergy
public import RequestProject.Archimedean.ComplexFibreSmoothScalarRealEnergy

set_option autoImplicit false

/-!
# Actual real disk-gradient energy from the global smooth Dolbeault norm

No local gradient estimate is inserted as an assumption. The disk energy
identity and the nonnegative exterior remainder of the original compact
surface form pairing give the bound with the exact Wirtinger factor 4.
Global real projection is used only through its already proved energy
contraction, not through any pointwise complex-gradient inequality.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance realDiskEnergyTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance realDiskEnergyMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance realDiskEnergyBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

include P A in
/-- An original smooth real scalar has at most four times its global
unpartitioned Dolbeault energy in any actual contained Euclidean disk.
The factor 4 is the proved local Wirtinger normalization. -/
theorem complexFibreSmoothRealScalar_roundDisk_energy_le
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (∫ p in WentworthCollar.roundDisk b,
      WentworthCollar.energy (complexFibreScalarRealDiskField
        C σ hSmooth f j b hBj) p) ≤
      4 * complexFibreScalarDbarEnergy C σ hSmooth P f := by
  have hExterior := complexFibreScalarFormEnergyDensity_exterior_nonneg
    C σ hSmooth P A (complexFibreGlobalScalarDbar C σ hSmooth f)
    j (Metric.closedBall (0 : ℂ) (Real.exp b)) (isCompact_closedBall _ _) hBj
  have hDisk := complexFibreScalarRealDisk_energy_integral
    C σ hSmooth f hf j b hBj
  rw [complexFibreIntegratedScalarFormPairing_dbar_self, hDisk] at hExterior
  simp only [Complex.sub_re, Complex.ofReal_re] at hExterior
  linarith

include P A in
/-- For arbitrary complex smooth data, its actual real part satisfies the
same geometric disk-gradient bound by the ORIGINAL complex Dolbeault energy.
This is the smooth geometric precursor of the real completed-graph H¹ bound. -/
theorem complexFibreSmoothScalar_realPart_roundDisk_energy_le
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (∫ p in WentworthCollar.roundDisk b,
      WentworthCollar.energy (complexFibreScalarRealDiskField
        C σ hSmooth (complexFibreSmoothScalarRealPart C σ hSmooth f)
        j b hBj) p) ≤
      4 * complexFibreScalarDbarEnergy C σ hSmooth P f := by
  let r := complexFibreSmoothScalarRealPart C σ hSmooth f
  have hr : ∀ p, (r.val p).im = 0 :=
    complexFibreSmoothScalarRealPart_im C σ hSmooth f
  have hDisk := complexFibreSmoothRealScalar_roundDisk_energy_le
    C σ hSmooth P A r hr j b hBj
  have hReal := complexFibreScalarDbarEnergy_realPart_le C σ hSmooth P A f
  dsimp only [r] at hDisk
  exact hDisk.trans (mul_le_mul_of_nonneg_left hReal (by norm_num))

end ArithCoh.Archimedean
end
