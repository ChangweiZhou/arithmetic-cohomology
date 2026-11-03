import RequestProject.Deligne.FRR.OrderNormIndex

/-! # FRR M5b, global half for a quotient `f|_p = a/b`

`log_card_quot_sub_eq_neg_log_finiteMass_norm_div`: for `a, b ≠ 0` in an order `A` with fraction
field `L ⊇ K`, `log #(A/aA) − log #(A/bA) = − log ∏_{v finite} |N_{L/K}(a/b)|_v`. The finite mass
is `|N_{K/ℚ}|⁻¹` (`neg_log_finiteMass_eq_log_abs_norm`), and `N_{L/K}` is multiplicative.
-/

set_option autoImplicit false
noncomputable section

open NumberField

namespace ArithCoh.Deligne.FRR

/-- `− log ∏_{v finite} |x|_v = log |N_{K/ℚ} x|` (product formula). -/
theorem neg_log_finiteMass_eq_log_abs_norm {K : Type*} [Field K] [NumberField K] (x : K)
    (hx : x ≠ 0) :
    -Real.log (∏ᶠ w : FinitePlace K, w x) = Real.log (((|Algebra.norm ℚ x| : ℚ) : ℝ)) := by
  have hprod := NumberField.prod_abs_eq_one hx
  rw [NumberField.InfinitePlace.prod_eq_abs_norm] at hprod
  rw [eq_inv_of_mul_eq_one_right hprod, Real.log_inv, neg_neg]

variable {A : Type*} [CommRing A] [IsDomain A] [Module.Free ℤ A] [Module.Finite ℤ A]
  (L : Type*) [Field L] [Algebra A L] [IsFractionRing A L]

/-- **The finite norm formula for a quotient of order elements.** -/
theorem log_card_quot_sub_eq_neg_log_finiteMass_norm_div (K : Type*) [Field K] [NumberField K]
    [Algebra K L] (a b : A) (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.log (Nat.card (A ⧸ Ideal.span ({a} : Set A)) : ℝ) -
        Real.log (Nat.card (A ⧸ Ideal.span ({b} : Set A)) : ℝ) =
      -Real.log (∏ᶠ w : FinitePlace K,
        w (Algebra.norm K (algebraMap A L a / algebraMap A L b))) := by
  have hinj := IsFractionRing.injective A L
  set y : L := algebraMap A L a
  set z : L := algebraMap A L b
  have hy : y ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha
  have hz : z ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
  haveI := isLocalization_int_of_isFractionRing (A := A) L
  haveI : CharZero L := by
    have hinjZ : Function.Injective (algebraMap ℤ L) := by
      rw [IsScalarTower.algebraMap_eq ℤ A L]
      exact hinj.comp algebraMap_int_injective_of_free
    exact charZero_of_injective_algebraMap hinjZ
  haveI : Module.Finite ℚ L :=
    Module.Finite.of_isLocalization ℤ A (Rₚ := ℚ) (Sₚ := L) (nonZeroDivisors ℤ)
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hNy : Algebra.norm K y ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy
  have hNz : Algebra.norm K z ≠ 0 := Algebra.norm_ne_zero_iff.mpr hz
  have hdiv : Algebra.norm K (y / z) = Algebra.norm K y / Algebra.norm K z := by
    rw [eq_div_iff hNz, ← map_mul, div_mul_cancel₀ y hz]
  have hNyz : Algebra.norm K (y / z) ≠ 0 := by rw [hdiv]; exact div_ne_zero hNy hNz
  rw [log_card_quot_eq_neg_log_finiteMass_norm L K a ha,
    log_card_quot_eq_neg_log_finiteMass_norm L K b hb,
    neg_log_finiteMass_eq_log_abs_norm _ hNy, neg_log_finiteMass_eq_log_abs_norm _ hNz,
    neg_log_finiteMass_eq_log_abs_norm _ hNyz, hdiv]
  have hq1 : Algebra.norm ℚ (Algebra.norm K y) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hNy
  have hq2 : Algebra.norm ℚ (Algebra.norm K z) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hNz
  have hqd : Algebra.norm ℚ (Algebra.norm K y / Algebra.norm K z) =
      Algebra.norm ℚ (Algebra.norm K y) / Algebra.norm ℚ (Algebra.norm K z) := by
    rw [eq_div_iff hq2, ← map_mul, div_mul_cancel₀ _ hNz]
  rw [hqd, abs_div, Rat.cast_div, Real.log_div]
  · exact_mod_cast abs_ne_zero.mpr hq1
  · exact_mod_cast abs_ne_zero.mpr hq2

end ArithCoh.Deligne.FRR
