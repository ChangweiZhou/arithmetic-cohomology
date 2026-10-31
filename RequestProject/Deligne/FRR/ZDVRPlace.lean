import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DiscreteValuationRing.Basic
/-! # The `K'`-rational place of a DVR with residue field `K'` (worker wF1, row Z15 (v))

* `frrZNeg : ℤᵐ⁰ → WithTop ℤ` (`0 ↦ ⊤`, `exp n ↦ −n`): multiplicative, strictly antitone, injective;
  `frrZAddOf w` the additive valuation `−log w` of a `ℤᵐ⁰`-valued valuation `w`.
* `O` a DVR, `F = Frac O`: `frrZMaxl O` (its unique height-one prime, `frrZMaxl_unique`),
  `frrZDVRVal O F` the order valuation `F → WithTop ℤ`; `frrZ_mem_range_of_le_one` (`w x ≤ 1 ⇒ x ∈ O`).
* `frrZDVRVal_unit`, `frrZDVRVal_const`: units, hence a subfield `j : K' → O`, have value `0` (FRR's `hK`).
* **`frrZDVRVal_rational`**: if `O = j(K') + 𝔪` (residue field `K'`), then `v f = v g`, `g ≠ 0` give
  `c ∈ K'` with `v f < v (f − j(c) g)` (FRR's `hres`).
-/
noncomputable section
set_option autoImplicit false
open WithZero
namespace ArithCoh.Deligne.FRR

/-- `ℤᵐ⁰ → WithTop ℤ`, `0 ↦ ⊤`, `exp n ↦ -n` (multiplicative to additive valuations). -/
def frrZNeg (x : ℤᵐ⁰) : WithTop ℤ := if x = 0 then ⊤ else ((-log x : ℤ) : WithTop ℤ)

theorem frrZNeg_zero : frrZNeg 0 = ⊤ := if_pos rfl

theorem frrZNeg_of_ne {x : ℤᵐ⁰} (hx : x ≠ 0) : frrZNeg x = ((-log x : ℤ) : WithTop ℤ) := if_neg hx

theorem frrZNeg_one : frrZNeg 1 = 0 := by rw [frrZNeg_of_ne one_ne_zero, log_one]; rfl

theorem frrZNeg_mul (x y : ℤᵐ⁰) : frrZNeg (x * y) = frrZNeg x + frrZNeg y := by
  by_cases hx : x = 0
  · simp [hx, frrZNeg_zero]
  by_cases hy : y = 0
  · simp [hy, frrZNeg_zero]
  rw [frrZNeg_of_ne hx, frrZNeg_of_ne hy, frrZNeg_of_ne (mul_ne_zero hx hy), log_mul hx hy]
  norm_cast; ring

theorem frrZNeg_anti {x y : ℤᵐ⁰} (h : x ≤ y) : frrZNeg y ≤ frrZNeg x := by
  by_cases hx : x = 0
  · rw [hx, frrZNeg_zero]; exact le_top
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le')
  rw [frrZNeg_of_ne hx, frrZNeg_of_ne hy]
  exact WithTop.coe_le_coe.mpr (neg_le_neg ((log_le_log hx hy).mpr h))

theorem frrZNeg_strictAnti {x y : ℤᵐ⁰} (hy : y ≠ 0) (h : x < y) : frrZNeg y < frrZNeg x := by
  by_cases hx : x = 0
  · rw [hx, frrZNeg_zero, frrZNeg_of_ne hy]; exact WithTop.coe_lt_top _
  rw [frrZNeg_of_ne hx, frrZNeg_of_ne hy]
  exact WithTop.coe_lt_coe.mpr (neg_lt_neg ((log_lt_log hx hy).mpr h))

theorem frrZNeg_injective : Function.Injective frrZNeg := fun x y h => by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (frrZNeg_strictAnti (ne_bot_of_gt hxy) hxy).ne'
  · exact hxy
  · exact absurd h (frrZNeg_strictAnti (ne_bot_of_gt hxy) hxy).ne

variable {F : Type*} [Field F]

/-- The additive valuation `-log w` of a `ℤᵐ⁰`-valued valuation. -/
def frrZAddOf (w : Valuation F ℤᵐ⁰) : AddValuation F (WithTop ℤ) :=
  AddValuation.of (fun x => frrZNeg (w x)) (by simp [frrZNeg_zero]) (by simp [frrZNeg_one])
    (fun x y => by
      rcases le_total (w x) (w y) with h | h
      · rw [min_eq_right (frrZNeg_anti h)]
        exact frrZNeg_anti ((w.map_add x y).trans (max_eq_right h).le)
      · rw [min_eq_left (frrZNeg_anti h)]
        exact frrZNeg_anti ((w.map_add x y).trans (max_eq_left h).le))
    (fun x y => by simp [frrZNeg_mul])

theorem frrZAddOf_apply (w : Valuation F ℤᵐ⁰) (x : F) : frrZAddOf w x = frrZNeg (w x) := rfl

open IsLocalRing IsDedekindDomain

variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- The closed point of a DVR as a height-one prime. -/
def frrZMaxl : HeightOneSpectrum O :=
  ⟨maximalIdeal O, (maximalIdeal.isMaximal O).isPrime, IsDiscreteValuationRing.not_a_field O⟩

theorem frrZMaxl_unique (v : HeightOneSpectrum O) : v = frrZMaxl O :=
  HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal (v.isPrime.isMaximal v.ne_bot))

variable {O} (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]

theorem frrZ_mem_range_of_le_one (x : F) (hx : (frrZMaxl O).valuation F x ≤ 1) :
    x ∈ (algebraMap O F).range :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one F x fun v => frrZMaxl_unique O v ▸ hx

variable {F} {K' : Type*} [Field K'] (j : K' →+* O)

variable (O F) in
/-- The order valuation of the DVR `O` on `F = Frac O`, additively. -/
def frrZDVRVal : AddValuation F (WithTop ℤ) := frrZAddOf ((frrZMaxl O).valuation F)

theorem frrZDVRVal_unit (u : O) (hu : IsUnit u) : frrZDVRVal O F (algebraMap O F u) = 0 := by
  rw [frrZDVRVal, frrZAddOf_apply, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.mpr fun h => (mem_maximalIdeal _).mp h hu, frrZNeg_one]

theorem frrZDVRVal_const (c : K') (hc : c ≠ 0) : frrZDVRVal O F (algebraMap O F (j c)) = 0 :=
  frrZDVRVal_unit _ ((isUnit_iff_ne_zero.mpr hc).map j)

/-- **Residue field `K'`**: if every element of `O` is congruent to a constant of `K'` modulo the maximal
ideal, then `v f = v g` gives `c ∈ K'` with `v f < v (f − c g)`. -/
theorem frrZDVRVal_rational (hsurj : ∀ x : O, ∃ c : K', x - j c ∈ maximalIdeal O) (f g : F)
    (hg : g ≠ 0) (h : frrZDVRVal O F f = frrZDVRVal O F g) :
    ∃ c : K', frrZDVRVal O F f < frrZDVRVal O F (f - algebraMap O F (j c) * g) := by
  set w := (frrZMaxl O).valuation F
  have hw : w f = w g := frrZNeg_injective h
  have hwg : w g ≠ 0 := (Valuation.ne_zero_iff w).mpr hg
  have h1 : w (f / g) ≤ 1 := by rw [map_div₀, hw, div_self hwg]
  obtain ⟨y, hy⟩ := frrZ_mem_range_of_le_one F _ h1
  obtain ⟨c, hc⟩ := hsurj y
  refine ⟨c, ?_⟩
  have hlt : w (algebraMap O F (y - j c)) < 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact (HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).mpr hc
  have heq : f - algebraMap O F (j c) * g = algebraMap O F (y - j c) * g := by
    rw [map_sub, hy, sub_mul, div_mul_cancel₀ f hg]
  show frrZNeg (w f) < frrZNeg (w _)
  rw [heq, map_mul, hw]
  apply frrZNeg_strictAnti hwg
  calc _ < 1 * w g := mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr hwg)
    _ = _ := one_mul _

end ArithCoh.Deligne.FRR
