/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import LocalSourceAssemblyNativeValued
import Iut.LogLink.Local

/-!
# Exact finite-unit analytic logarithm, without the CFT import graph

Selected analytical proof port of LogShellIdent: the ORIGINAL nrm-one unit
subgroup, finite-residue q-1 exponent, and actual p-adic power series. Only
the residue-field power law is used; no CFT/Brauer/tensor-volume theorem is
imported. The norm comparison is an explicit SAME-field canonical valuation
identity, not a new scaling/continuity hypothesis in the final constructor.
UNVERIFIED draft.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.LocalSourceAssemblyNativeLogFinite

open PadicField PadicLogVolume IsLocalRing
open LocalAllLogCompletionNorm
open scoped Valued

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K]

/-- The SAME original norm-one subgroup, with its original field values. -/
def unitGroup (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
    [Algebra.IsAlgebraic ℚ_[p] K] :
    Subgroup Kˣ where
  carrier := {u | nrm p K (u : K) = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by simp_all
  inv_mem' {a} ha := by simp_all [Units.val_inv_eq_inv_val]

variable [FiniteDimensional ℚ_[p] K]

/-- Exact original unitOfNrm construction on the actual LCF integer ring. -/
def unitOfNrm (x : K) (hx : nrm p K x = 1) : (𝒪 p K)ˣ where
  val := Integers.mk x hx.le
  inv := Integers.mk x⁻¹ (by rw [nrm_inv, hx, inv_one])
  val_inv := Integers.ext (by
    have : x ≠ 0 := fun h => by rw [h, nrm_eq_zero_iff.2 rfl] at hx; exact zero_ne_one hx
    simp [this])
  inv_val := Integers.ext (by
    have : x ≠ 0 := fun h => by rw [h, nrm_eq_zero_iff.2 rfl] at hx; exact zero_ne_one hx
    simp [this])

/-- The original finite residue multiplicative group, no unit-filtration
or class-field theorem required. -/
theorem pow_q_sub_one_nrm_lt (u : unitGroup p K) :
    nrm p K (((u : Kˣ) : K) ^ (q p K - 1) - 1) < 1 := by
  let v : (𝒪 p K)ˣ := unitOfNrm ((u : Kˣ) : K) u.property
  have hv : (((v : 𝒪 p K) : K)) = ((u : Kˣ) : K) := rfl
  let r : (𝒪 p K)ˣ →* (𝓴 p K)ˣ := Units.map (residue (𝒪 p K)).toMonoidHom
  have hr : r (v ^ (q p K - 1)) = 1 := by
    rw [map_pow, show q p K - 1 = Nat.card (𝓴 p K)ˣ from (Nat.card_units _).symm]
    exact pow_card_eq_one'
  have he : residue (𝒪 p K) (((v : 𝒪 p K) ^ (q p K - 1))) =
      residue (𝒪 p K) 1 := by
    rw [map_one]
    exact congrArg Units.val hr
  have hm := (Ideal.Quotient.eq).mp he
  have hn := (Integers.mem_maximalIdeal_iff).mp hm
  simpa only [Integers.coe_sub, Integers.coe_pow, Integers.coe_one, hv] using hn

section Valued

variable [Valued K (WithZero (Multiplicative ℤ))]
  [Valuation.RankOne (Valued.v : Valuation K (WithZero (Multiplicative ℤ)))]
  [CompleteSpace K] [CharZero K]
  (hball : ∀ x : K, ‖x‖ ≤ 1 ↔ nrm p K x ≤ 1)
include hball

theorem norm_eq_one_iff_nrm (x : K) : ‖x‖ = 1 ↔ nrm p K x = 1 := by
  have h1 := norm_le_norm_iff hball x 1
  have h2 := norm_le_norm_iff hball 1 x
  rw [norm_one, nrm_one] at h1 h2
  constructor
  · intro h; exact le_antisymm (h1.1 h.le) (h2.1 h.ge)
  · intro h; exact le_antisymm (h1.2 h.le) (h2.2 h.ge)

theorem norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [norm_lt_one_iff' hball, show (p : K) = algebraMap ℚ_[p] K (p : ℚ_[p]) by simp,
    nrm_algebraMap, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

theorem pow_q_sub_one_principal (u : unitGroup p K) :
    ‖((u : Kˣ) : K) ^ (q p K - 1) - 1‖ < 1 :=
  (norm_lt_one_iff' hball _).mpr (pow_q_sub_one_nrm_lt u)

omit hball in
theorem q_sub_one_ne_zero : ((q p K - 1 : ℕ) : K) ≠ 0 := by
  have := one_lt_q p K
  exact Nat.cast_ne_zero.2 (by omega)

/-- The SAME finite-field unit logarithm recipe as the original proof. -/
def logU : unitGroup p K →* Multiplicative K where
  toFun u := Multiplicative.ofAdd
    (((q p K - 1 : ℕ) : K)⁻¹ * padicLog (((u : Kˣ) : K) ^ (q p K - 1)))
  map_one' := by simp
  map_mul' x y := by
    simp only [Subgroup.coe_mul, Units.val_mul, mul_pow]
    rw [padicLog_mul hp.out (norm_p_lt_one hball) (pow_q_sub_one_principal hball x)
      (pow_q_sub_one_principal hball y), mul_add, ofAdd_add]

theorem logU_apply (u : unitGroup p K) :
    (logU hball u).toAdd = ((q p K - 1 : ℕ) : K)⁻¹ *
      padicLog (((u : Kˣ) : K) ^ (q p K - 1)) := rfl

theorem logU_of_principal (u : unitGroup p K) (hu : ‖((u : Kˣ) : K) - 1‖ < 1) :
    (logU hball u).toAdd = padicLog ((u : Kˣ) : K) := by
  rw [logU_apply, padicLog_pow hp.out (norm_p_lt_one hball) hu, ← mul_assoc,
    inv_mul_cancel₀ (q_sub_one_ne_zero (p := p)), one_mul]

/-- The logarithm is a genuine isometry on its original small ball. -/
theorem norm_padicLog_one_add {a : K} (ha : ‖a‖ ≤ ‖2 * (p : K)‖) :
    ‖padicLog (1 + a)‖ = ‖a‖ :=
  Iut.LogLink.norm_padicLog_one_add hp.out (norm_p_lt_one hball) ha

end Valued
end Iut.SourceFaithful.LocalSourceAssemblyNativeLogFinite

#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogFinite.pow_q_sub_one_nrm_lt
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogFinite.logU
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogFinite.norm_padicLog_one_add
