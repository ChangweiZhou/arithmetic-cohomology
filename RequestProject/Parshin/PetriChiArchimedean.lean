module

public import RequestProject.Parshin.ExternalInputs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith

/-!
# Archimedean χ-side (M4-ARCH, parallel helper for M4)

This module builds the archimedean half of the Petri/χ ledger in parallel
with the main M4 worker (`PetriChiLedger.lean`, which constructs `Ind`, the
χ-section, and the finite divisor degrees). It owns ONLY this file.

**What it provides.** For each complex embedding `σ : K → ℂ` (the
`numRealEmbed + numComplexEmbed` places of the data layer), the archimedean
norm of the χ-section's component, computed with M5's metrized Deligne
pairing:
`chiNorm i = m5DelignePairingNorm P_i (χ_{σ_i}) = ‖χ_{σ_i}‖ * genNorm_i`
(see `ArithCoh.Archimedean.M5DeligneMetric`; the formula here is
definitionally the same). From these norms it constructs
`S = Σ_σ log ‖χ_σ‖`, the archimedean χ-norm sum, and proves the properties
the main M4 worker's final assembly needs:
well-definedness (finite sum), sign behavior per the frozen convention, and
the interface lemma `chi_arch_discharge` discharging
`ExternalInputs.chi_arch`.

**Interface.** `ArchimedeanChiData` (section norms per embedding) → `S` →
properties. The χ-section itself is constructed by the main M4 worker and is
the EXPLICIT hypothesis here: `archimedeanChiDataOfScalars` takes the
section's scalar coordinates `chiScalar i` (nonzero) and the M5 metrized
pairing generator norms `genNorm i`, and builds the data via the M5 norm
formula. The main worker instantiates this with its section.

**Conventions (frozen).**
* Sign: `ExternalInputs.chi_degree` states `18 * hF = chiDiv - chiArch`, so
  the archimedean contribution is SUBTRACTED. Hence `chiArch = S` is the plain
  sum `Σ_σ log ‖χ_σ‖` (Arakelov degree convention).
* Decision A (δF normalization) is untouched; this module never redefines it.
* Decisions B1, C are respected. de Jong Prop 9.6 is never cited.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ArithCoh.Parshin

/-- Archimedean data of the χ-section (M4-ARCH interface).

For each embedding place `i`, `chiNorm i` is the archimedean norm of the
χ-section's component at that place, computed with M5's metrized Deligne
pairing (see `archimedeanChiDataOfScalars` for the M5-formula instantiation).
The χ-section itself is the explicit hypothesis of the main M4 worker. -/
structure ArchimedeanChiData (X : StableArithmeticCurve) where
  chiNorm : Fin (X.numRealEmbed + X.numComplexEmbed) → ℝ
  chiNorm_pos : ∀ i, 0 < chiNorm i

/-- `S`: the archimedean χ-norm sum `Σ_σ log ‖χ_σ‖`.

A finite sum over the finitely many embedding places; hence well-defined.
The sign convention is frozen by `ExternalInputs.chi_degree`:
`18 * hF = chiDiv - chiArch`, so this sum is the SUBTRACTED archimedean term. -/
def archChiSum (X : StableArithmeticCurve) (A : ArchimedeanChiData X) : ℝ :=
  ∑ i : Fin (X.numRealEmbed + X.numComplexEmbed), Real.log (A.chiNorm i)

/-- With no archimedean places the sum is zero. -/
theorem archChiSum_of_no_embeddings (X : StableArithmeticCurve)
    (h : X.numRealEmbed + X.numComplexEmbed = 0)
    (A : ArchimedeanChiData X) :
    archChiSum X A = 0 := by
  have hempty : ∀ i : Fin (X.numRealEmbed + X.numComplexEmbed), False := by
    intro i
    have hlt := i.isLt
    omega
  unfold archChiSum
  apply Finset.sum_eq_zero
  intro i _
  exact (hempty i).elim

/-- If every archimedean χ-norm is at least 1, the sum is nonnegative. -/
theorem archChiSum_nonneg_of_one_le (X : StableArithmeticCurve)
    (A : ArchimedeanChiData X) (h : ∀ i, 1 ≤ A.chiNorm i) :
    0 ≤ archChiSum X A := by
  unfold archChiSum
  apply Finset.sum_nonneg
  intro i _
  exact Real.log_nonneg (h i)

/-- If every archimedean χ-norm is at most 1, the sum is nonpositive. -/
theorem archChiSum_nonpos_of_le_one (X : StableArithmeticCurve)
    (A : ArchimedeanChiData X) (h : ∀ i, A.chiNorm i ≤ 1) :
    archChiSum X A ≤ 0 := by
  unfold archChiSum
  apply Finset.sum_nonpos
  intro i _
  exact Real.log_nonpos (A.chiNorm_pos i).le (h i)

/-- Build the archimedean χ-data from the χ-section's scalar coordinates and
the M5 metrized-Deligne-pairing generator norms.

This is the M5 connection: for the metrized pairing line `P` at a place,
`M5DeligneMetric.m5DelignePairingNorm P z = ‖z‖ * P.genNorm`, and the norm
formula here is definitionally the same. The main M4 worker supplies
`chiScalar i` (the χ-section's archimedean component — its explicit section
hypothesis, nonzero) and `genNorm i` (from M5's `M5MetrizedDelignePairing`). -/
def archimedeanChiDataOfScalars (X : StableArithmeticCurve)
    (chiScalar : Fin (X.numRealEmbed + X.numComplexEmbed) → ℂ)
    (hne : ∀ i, chiScalar i ≠ 0)
    (genNorm : Fin (X.numRealEmbed + X.numComplexEmbed) → ℝ)
    (hpos : ∀ i, 0 < genNorm i) : ArchimedeanChiData X where
  chiNorm := fun i => ‖chiScalar i‖ * genNorm i
  chiNorm_pos := fun i => mul_pos (norm_pos_iff.mpr (hne i)) (hpos i)

/-- The sum for scalar-built data splits into the section part and the
metric part. -/
theorem archChiSum_ofScalars (X : StableArithmeticCurve)
    (chiScalar : Fin (X.numRealEmbed + X.numComplexEmbed) → ℂ)
    (hne : ∀ i, chiScalar i ≠ 0)
    (genNorm : Fin (X.numRealEmbed + X.numComplexEmbed) → ℝ)
    (hpos : ∀ i, 0 < genNorm i) :
    archChiSum X (archimedeanChiDataOfScalars X chiScalar hne genNorm hpos)
      = ∑ i : Fin (X.numRealEmbed + X.numComplexEmbed),
          (Real.log ‖chiScalar i‖ + Real.log (genNorm i)) := by
  unfold archChiSum archimedeanChiDataOfScalars
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_mul (norm_pos_iff.mpr (hne i)).ne' (hpos i).ne']

/-- Discharge of `ExternalInputs.chi_arch`.

Whatever real values the main M4 worker assigns to `chiArch` and `S`, if
both are the archimedean χ-norm sum, the field holds. In practice the main
worker sets `S := archChiSum X A` and `chiArch := archChiSum X A`, and this
lemma closes `chi_arch` for its `ExternalInputs` record. -/
theorem chi_arch_discharge (X : StableArithmeticCurve)
    (A : ArchimedeanChiData X) {chiArch_val S_val : ℝ}
    (hchi : chiArch_val = archChiSum X A)
    (hS : S_val = archChiSum X A) :
    chiArch_val = S_val := by
  rw [hchi, hS]

end ArithCoh.Parshin
