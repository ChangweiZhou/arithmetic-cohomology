module

public import RequestProject.Jorgenson.Degeneration.FaySewingInverse
public import RequestProject.Jorgenson.Degeneration.PlumbingFamily
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # One actual parameter sequence for finitely many sewing constructions

A tail of 1/(n+1) satisfies every fixed collar and Neumann smallness condition.
The same nonzero plumbing parameter is used for every member of a finite
collection, including constructions on different fixed normalizations.
-/

@[expose] public noncomputable section

open Set Topology Filter

namespace ArithCoh.Jorgenson.Degeneration.Fay

open Plumbing

structure SewingRegion where
  kernel : KernelColumns
  radius : ℝ
  radius_pos : 0 < radius

def parameterValue (n : ℕ) : ℂ := 1 / ((n : ℂ) + 1)

theorem parameterValue_ne_zero (n : ℕ) : parameterValue n ≠ 0 :=
  div_ne_zero one_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)

theorem parameterValue_tendsto : Tendsto parameterValue atTop (𝓝 (0 : ℂ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem exists_common_cutoff {ι : Type*} [Fintype ι] (R : ι → SewingRegion) :
    ∃ N : ℕ, ∀ n ≥ N, ‖parameterValue n‖ < (1 / 16 : ℝ) ∧
      ∀ i, ‖parameterValue n‖ < (R i).radius / 2 ∧ (R i).kernel.admissible (parameterValue n) := by
  have hn : Tendsto (fun n => ‖parameterValue n‖) atTop (𝓝 (0 : ℝ)) := by
    simpa using parameterValue_tendsto.norm
  have hsmall := hn.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16)
  have hi (i : ι) : ∀ᶠ n in atTop,
      ‖parameterValue n‖ < (R i).radius / 2 ∧ (R i).kernel.admissible (parameterValue n) := by
    filter_upwards [hn.eventually_lt_const (half_pos (R i).radius_pos),
      (R i).kernel.eventually_admissible parameterValue parameterValue_tendsto] with n h₁ h₂
    exact ⟨h₁, h₂⟩
  have hall : ∀ᶠ n in atTop, ∀ i, ‖parameterValue n‖ < (R i).radius / 2 ∧
      (R i).kernel.admissible (parameterValue n) := eventually_all.mpr hi
  apply eventually_atTop.mp
  filter_upwards [hsmall, hall] with n hs ha
  exact ⟨hs, ha⟩

def commonCutoff {ι : Type*} [Fintype ι] (R : ι → SewingRegion) : ℕ :=
  Classical.choose (exists_common_cutoff R)

theorem commonCutoff_spec {ι : Type*} [Fintype ι] (R : ι → SewingRegion) (n : ℕ)
    (hn : commonCutoff R ≤ n) : ‖parameterValue n‖ < (1 / 16 : ℝ) ∧
      ∀ i, ‖parameterValue n‖ < (R i).radius / 2 ∧ (R i).kernel.admissible (parameterValue n) :=
  Classical.choose_spec (exists_common_cutoff R) n hn

def commonParameter {ι : Type*} [Fintype ι] (R : ι → SewingRegion) (n : ℕ) : Parameter where
  value := parameterValue (n + commonCutoff R)
  nonzero := parameterValue_ne_zero _
  small := (commonCutoff_spec R _ (by omega)).1

theorem commonParameter_good {ι : Type*} [Fintype ι] (R : ι → SewingRegion) (i : ι) (n : ℕ) :
    ‖(commonParameter R n).value‖ < (R i).radius / 2 ∧
      (R i).kernel.admissible (commonParameter R n).value :=
  (commonCutoff_spec R _ (by omega)).2 i

theorem commonParameter_tendsto {ι : Type*} [Fintype ι] (R : ι → SewingRegion) :
    Tendsto (fun n => (commonParameter R n).value) atTop (𝓝 (0 : ℂ)) := by
  have hs : Tendsto (fun n : ℕ => n + commonCutoff R) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  exact parameterValue_tendsto.comp hs

theorem commonParameter_tendsto_punctured {ι : Type*} [Fintype ι] (R : ι → SewingRegion) :
    Tendsto (fun n => (commonParameter R n).value) atTop (𝓝[≠] (0 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨commonParameter_tendsto R, Eventually.of_forall (fun n => (commonParameter R n).nonzero)⟩

end ArithCoh.Jorgenson.Degeneration.Fay
