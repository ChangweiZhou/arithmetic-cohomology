import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span

/-! # E09: the chart rings `R[x,y]/(xy − ϖⁿ)` at the origin (worker wF1)

`frrChartRel ϖ n := X 0 * X 1 − C (ϖ ^ n)` in `MvPolynomial (Fin 2) R`, `frrChart ϖ n` the quotient.
* `frrChart_origin_eq_xy`: for `n ≥ 1`, the ideal of the origin `(ϖ, x, y)` of `frrChart ϖ n` contains `ϖⁿ`, and for
  `n = 1` it equals `(x, y)`: the blow-up chart `R[x,y]/(xy − ϖ)` has a two-generated maximal ideal at the node
  (with `dim = 2`, this is regularity of the chart at the node);
* `frrChartBlowup ϖ n i`: the `i`-th resolution chart map `R[x,y]/(xy − ϖⁿ) → R[u,v]/(uv − ϖ)` (`frrChartBlowup_x/_y`);
* `frrChartRel_mem_sq`: for `n ≥ 2`, `xy − ϖⁿ ∈ (ϖ, x, y)²` in `R[x,y]`, so the cotangent space of the Weierstrass
  node of thickness `n` is that of `R[x,y]` (not regular; one blow-up is needed per unit of thickness).
-/

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ArithCoh.Deligne.FRR
variable {R : Type*} [CommRing R]

/-- `xy − ϖⁿ` in `R[x,y]`. -/
def frrChartRel (ϖ : R) (n : ℕ) : MvPolynomial (Fin 2) R := X 0 * X 1 - C (ϖ ^ n)

/-- The chart ring `R[x,y]/(xy − ϖⁿ)`. -/
abbrev frrChart (ϖ : R) (n : ℕ) := MvPolynomial (Fin 2) R ⧸ Ideal.span {frrChartRel ϖ n}

/-- The origin ideal `(ϖ, x, y)` of `R[x,y]`. -/
def frrOriginIdeal (ϖ : R) : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {C ϖ, X 0, X 1}

theorem frrChartRel_mem_sq (ϖ : R) (n : ℕ) (hn : 2 ≤ n) :
    frrChartRel ϖ n ∈ frrOriginIdeal ϖ ^ 2 := by
  have hx : (X 0 : MvPolynomial (Fin 2) R) ∈ frrOriginIdeal ϖ := Ideal.subset_span (by simp)
  have hy : (X 1 : MvPolynomial (Fin 2) R) ∈ frrOriginIdeal ϖ := Ideal.subset_span (by simp)
  have hp : (C ϖ : MvPolynomial (Fin 2) R) ∈ frrOriginIdeal ϖ := Ideal.subset_span (by simp)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hxy : (X 0 * X 1 : MvPolynomial (Fin 2) R) ∈ frrOriginIdeal ϖ ^ 2 := by
    rw [pow_two]; exact Ideal.mul_mem_mul hx hy
  have hpp : (C (ϖ ^ (2 + m)) : MvPolynomial (Fin 2) R) ∈ frrOriginIdeal ϖ ^ 2 := by
    rw [pow_add, map_mul, pow_two ϖ, map_mul]
    refine Ideal.mul_mem_right _ _ ?_
    rw [pow_two]; exact Ideal.mul_mem_mul hp hp
  exact Ideal.sub_mem _ hxy hpp

/-- In `R[x,y]/(xy − ϖ)`, `(ϖ, x, y) = (x, y)`. -/
theorem frrChart_origin_eq_xy (ϖ : R) :
    (frrOriginIdeal ϖ).map (Ideal.Quotient.mk (Ideal.span {frrChartRel ϖ 1})) =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {frrChartRel ϖ 1}) (X 0),
        Ideal.Quotient.mk (Ideal.span {frrChartRel ϖ 1}) (X 1)} := by
  set q := Ideal.Quotient.mk (Ideal.span {frrChartRel ϖ 1})
  have hrel : q (C ϖ) = q (X 0) * q (X 1) := by
    rw [← map_mul, eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact Ideal.subset_span (by simp [frrChartRel])
  rw [frrOriginIdeal, Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · rw [hrel]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
  · rw [Ideal.span_le]
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact Ideal.subset_span ⟨X 0, by simp, rfl⟩
    · exact Ideal.subset_span ⟨X 1, by simp, rfl⟩

/-- The images `x ↦ uⁱ vⁱ⁻¹`, `y ↦ uⁿ⁻ⁱ vⁿ⁻ⁱ⁺¹` of the coordinates in the `i`-th chart. -/
def frrChartBlowupVal (n i : ℕ) : Fin 2 → MvPolynomial (Fin 2) R :=
  fun j => if j = 0 then X 0 ^ i * X 1 ^ (i - 1) else X 0 ^ (n - i) * X 1 ^ (n - i + 1)

/-- **The `i`-th resolution chart of the node of thickness `n`.** The ring map
`R[x,y]/(xy − ϖⁿ) → R[u,v]/(uv − ϖ)`, `x ↦ uⁱ vⁱ⁻¹`, `y ↦ uⁿ⁻ⁱ vⁿ⁻ⁱ⁺¹` (`1 ≤ i ≤ n`), well defined since
`xy ↦ (uv)ⁿ = ϖⁿ`. The `n` charts `i = 1, …, n` each contain one node `u = v = 0` of the special fibre. -/
def frrChartBlowup (ϖ : R) (n i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : frrChart ϖ n →+* frrChart ϖ 1 := by
  refine Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp
    (MvPolynomial.eval₂Hom C (frrChartBlowupVal (R := R) n i))) ?_
  intro a ha
  rw [Ideal.mem_span_singleton] at ha
  obtain ⟨b, rfl⟩ := ha
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul]
  apply Ideal.mul_mem_right
  rw [Ideal.mem_span_singleton]
  have hpow : (X 0 ^ i * X 1 ^ (i - 1) * (X 0 ^ (n - i) * X 1 ^ (n - i + 1)) :
      MvPolynomial (Fin 2) R) = (X 0 * X 1) ^ n := by
    have e1 : i + (n - i) = n := by omega
    have e2 : i - 1 + (n - i + 1) = n := by omega
    calc (X 0 ^ i * X 1 ^ (i - 1) * (X 0 ^ (n - i) * X 1 ^ (n - i + 1)) : MvPolynomial (Fin 2) R)
        = X 0 ^ (i + (n - i)) * X 1 ^ (i - 1 + (n - i + 1)) := by ring
      _ = _ := by rw [e1, e2, mul_pow]
  have hev : (MvPolynomial.eval₂Hom C (frrChartBlowupVal (R := R) n i)) (frrChartRel ϖ n) =
      (X 0 * X 1) ^ n - (C ϖ) ^ n := by
    simp only [frrChartRel, map_sub, map_mul, map_pow, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, frrChartBlowupVal]
    simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    linear_combination hpow
  have hd := sub_dvd_pow_sub_pow (X 0 * X 1 : MvPolynomial (Fin 2) R) (C ϖ) n
  rw [← hev] at hd
  simpa only [frrChartRel, pow_one] using hd

theorem frrChartBlowup_x (ϖ : R) (n i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
    frrChartBlowup ϖ n i hi hin (Ideal.Quotient.mk _ (X 0)) =
      Ideal.Quotient.mk _ (X 0 ^ i * X 1 ^ (i - 1)) := by
  simp [frrChartBlowup, frrChartBlowupVal]

theorem frrChartBlowup_y (ϖ : R) (n i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
    frrChartBlowup ϖ n i hi hin (Ideal.Quotient.mk _ (X 1)) =
      Ideal.Quotient.mk _ (X 0 ^ (n - i) * X 1 ^ (n - i + 1)) := by
  simp [frrChartBlowup, frrChartBlowupVal]

end ArithCoh.Deligne.FRR
