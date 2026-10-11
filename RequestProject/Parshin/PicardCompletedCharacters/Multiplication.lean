import RequestProject.Parshin.PicardCompletedCharacters.Products
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardCompletedCharacters
open MvPowerSeries PicardToricIntegration
variable {R : Type*} [CommRing R]
local instance MultiplicationSelfAction (s : R) : MulAction (SeriesNode s) (SeriesNode s) :=
  Monoid.toMulAction _
local instance MultiplicationSelfModule (s : R) : Module (SeriesNode s) (SeriesNode s) :=
  Semiring.toModule
lemma slice_fixed_coeff (i : ZMod 3) (p : BivariateSeries R)
    (hp : slice i p = p) (d : Fin 2 →₀ ℕ) (hd : weight d ≠ i) : coeff d p = 0 := by
  have h := congrArg (coeff d) hp
  rw [slice_coeff,if_neg hd] at h
  exact h.symm
lemma slice_idempotent (i : ZMod 3) (p : BivariateSeries R) :
    slice i (slice i p) = slice i p := by
  ext d
  rw [slice_coeff,slice_coeff]
  split_ifs <;> rfl
lemma slice_mul_fixed (i j : ZMod 3) (p q : BivariateSeries R)
    (hp : slice i p = p) (hq : slice j q = q) :
    slice (i+j) (p*q) = p*q := by
  ext d
  rw [slice_coeff]
  split_ifs with hd
  · rfl
  · symm
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro e he
    have heq : e.1 + e.2 = d := Finset.mem_antidiagonal.mp he
    by_cases hi : weight e.1 = i
    · have hj : weight e.2 ≠ j := by
        intro hj
        apply hd
        rw [← heq,weight_add,hi,hj]
      rw [slice_fixed_coeff j q hq _ hj,mul_zero]
    · rw [slice_fixed_coeff i p hp _ hi,zero_mul]

/-- Actual character components multiply in the sum character. -/
theorem projection_mul_fixed (s : R) (i j : ZMod 3) (x y : SeriesNode s)
    (hx : projection s i x = x) (hy : projection s j y = y) :
    projection s (i+j) (x*y) = x*y := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
  have he : Ideal.Quotient.mk (Ideal.span {seriesNodeEquation s}) p *
      Ideal.Quotient.mk (Ideal.span {seriesNodeEquation s}) q =
      Ideal.Quotient.mk (Ideal.span {seriesNodeEquation s}) (slice i p * slice j q) := by
    rw [map_mul]
    exact congrArg₂ (· * ·) hx.symm hy.symm
  rw [he,projection_mk]
  rw [slice_mul_fixed i j _ _ (slice_idempotent i p) (slice_idempotent j q)]
end ArithCoh.Parshin.PicardCompletedCharacters
