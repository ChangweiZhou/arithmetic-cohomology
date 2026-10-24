module

public import RequestProject.Faltings.ActualArithmeticChiTorsion
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The paper's normalized Haar Euler expression on actual cohomology

Every lattice here is the literal image of the actual free quotient of H⁰
or H¹. The two Haar measures are allowed to carry arbitrary positive mass,
even in dimension zero. Their common scale cancels, as required for Haar
measure on a formal difference. The base covolume is left literal.

This is not a metric construction: transporting the actual original λ norm
through the proved cohomology determinant contraction to this formal Haar
pair remains an explicit obligation. No equality asserting that transport
is accepted as a field, and no RR recurrence occurs in the definition.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace ArithCoh.Faltings.ActualRR

variable {R P0 P1 : Type*} [CommRing R]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  (d : P0 →ₗ[R] P1)

abbrev integralH0 := LinearMap.ker d
abbrev integralH0Torsion := Submodule.torsion R (integralH0 d)
abbrev integralH0Free := integralH0 d ⧸ integralH0Torsion d

section HaarScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- Actual fundamental-domain volume, not a definition by a desired degree
formula. The result is valid also when E has dimension zero. -/
theorem actualHaarCovolume_smul (a : ℝ) (ha : 0 < a) :
    ZLattice.covolume Λ (ENNReal.ofReal a • μ) = a * ZLattice.covolume Λ μ := by
  letI : Measure.IsAddHaarMeasure (ENNReal.ofReal a • μ) :=
    Measure.IsAddHaarMeasure.smul μ (ENNReal.ofReal_ne_zero_iff.mpr ha)
      ENNReal.ofReal_ne_top
  let b := Module.Free.chooseBasis ℤ Λ
  rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ (ENNReal.ofReal a • μ)
      (ZLattice.isAddFundamentalDomain b (ENNReal.ofReal a • μ)),
    measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal ha.le,
    ← ZLattice.covolume_eq_measure_fundamentalDomain Λ μ
      (ZLattice.isAddFundamentalDomain b μ)]

end HaarScaling

section Cohomology

variable {E0 E1 : Type*}
  [NormedAddCommGroup E0] [NormedSpace ℝ E0] [FiniteDimensional ℝ E0]
  [MeasurableSpace E0] [BorelSpace E0]
  [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
  [MeasurableSpace E1] [BorelSpace E1]
  (j0 : integralH0Free d →ₗ[ℤ] E0) (j1 : integralH1Free d →ₗ[ℤ] E1)

/-- Faltings' normalized Haar Euler expression on the actual cohomology.
For its arithmetic interpretation j0,j1 are faithful real realizations with
discrete full image lattices, μ0,μ1 are the λ-induced formal Haar pair, and
the two torsion carriers are finite. None of these is inferred from the
formula or from an RR recurrence. -/
def actualCohomologyHaarChi (μ0 : Measure E0) (μ1 : Measure E1) (baseCovolume : ℝ) : ℝ :=
  -Real.log (ZLattice.covolume (LinearMap.range j0) μ0 /
      (Nat.card (integralH0Torsion d) : ℝ)) +
    Real.log (ZLattice.covolume (LinearMap.range j1) μ1 /
      (Nat.card (integralH1Torsion d) : ℝ)) +
    ((Module.finrank R (integralH0 d) : ℝ) - Module.finrank R (integralH1 d)) *
      Real.log baseCovolume

variable [DiscreteTopology (LinearMap.range j0)] [IsZLattice ℝ (LinearMap.range j0)]
  [DiscreteTopology (LinearMap.range j1)] [IsZLattice ℝ (LinearMap.range j1)]
  [Finite (integralH0Torsion d)] [Finite (integralH1Torsion d)]
  (μ0 : Measure E0) (μ1 : Measure E1)
  [Measure.IsAddHaarMeasure μ0] [Measure.IsAddHaarMeasure μ1]

theorem actualCohomologyHaarChi_expand (baseCovolume : ℝ) :
    actualCohomologyHaarChi d j0 j1 μ0 μ1 baseCovolume =
      -Real.log (ZLattice.covolume (LinearMap.range j0) μ0) +
        Real.log (Nat.card (integralH0Torsion d) : ℝ) +
        Real.log (ZLattice.covolume (LinearMap.range j1) μ1) -
        Real.log (Nat.card (integralH1Torsion d) : ℝ) +
        ((Module.finrank R (integralH0 d) : ℝ) - Module.finrank R (integralH1 d)) *
          Real.log baseCovolume := by
  have h0 : (Nat.card (integralH0Torsion d) : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos.ne' : Nat.card _ ≠ 0)
  have h1 : (Nat.card (integralH1Torsion d) : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos.ne' : Nat.card _ ≠ 0)
  unfold actualCohomologyHaarChi
  rw [Real.log_div (ZLattice.covolume_ne_zero (LinearMap.range j0) μ0) h0,
    Real.log_div (ZLattice.covolume_ne_zero (LinearMap.range j1) μ1) h1]
  ring

/-- The individual Haar measures are only determined up to common scale.
This proves that their formal-difference Euler value is well defined under
that ambiguity, including rank-zero terms. -/
theorem actualCohomologyHaarChi_common_scale (baseCovolume a : ℝ) (ha : 0 < a) :
    actualCohomologyHaarChi d j0 j1 (ENNReal.ofReal a • μ0) (ENNReal.ofReal a • μ1)
      baseCovolume = actualCohomologyHaarChi d j0 j1 μ0 μ1 baseCovolume := by
  letI : Measure.IsAddHaarMeasure (ENNReal.ofReal a • μ0) :=
    Measure.IsAddHaarMeasure.smul μ0 (ENNReal.ofReal_ne_zero_iff.mpr ha)
      ENNReal.ofReal_ne_top
  letI : Measure.IsAddHaarMeasure (ENNReal.ofReal a • μ1) :=
    Measure.IsAddHaarMeasure.smul μ1 (ENNReal.ofReal_ne_zero_iff.mpr ha)
      ENNReal.ofReal_ne_top
  rw [actualCohomologyHaarChi_expand, actualCohomologyHaarChi_expand,
    actualHaarCovolume_smul _ μ0 a ha, actualHaarCovolume_smul _ μ1 a ha,
    Real.log_mul ha.ne' (ZLattice.covolume_ne_zero (LinearMap.range j0) μ0),
    Real.log_mul ha.ne' (ZLattice.covolume_ne_zero (LinearMap.range j1) μ1)]
  ring

end Cohomology
end ArithCoh.Faltings.ActualRR
