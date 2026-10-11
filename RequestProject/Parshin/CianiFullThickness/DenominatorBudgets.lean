module
public import RequestProject.Parshin.CianiFullThickness.Moving
public import RequestProject.Parshin.CianiFullThickness.Size
public import RequestProject.Parshin.CianiFullThickness.LogBudget
public import RequestProject.Parshin.CianiSkeletalAudit.Arithmetic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiFullThickness
open ArithCoh.Parshin.CianiSkeletalAudit

private theorem fraction_equation (N D : ℤ) (hd : D ≠ 0) :
    ((Rat.divInt N D : ℚ):ℝ)*(D:ℝ) = (N:ℝ) := by
  rw [Rat.divInt_eq_div]
  push_cast
  exact div_mul_cancel₀ _ (by exact_mod_cast hd)

private theorem fraction_squared (N D : ℤ) (hd : D ≠ 0) :
    ((Rat.divInt N D : ℚ):ℝ)^2*((D.natAbs:ℝ))^2 = ((N.natAbs:ℝ))^2 := by
  have h := congrArg (fun x : ℝ => x^2) (fraction_equation N D hd)
  simpa [mul_pow, Int.cast_natAbs, Int.cast_abs, sq_abs] using h

/-- Full moving-quotient half-discriminant estimate, with actual Rat.den. -/
theorem moving_denominator_budget (P Q : ℤ) (hcop : IsCoprime P Q)
    (hP : 0 < P) (hQ : 0 < Q) (hQP : Q ≤ 2*P) (hne : P ≠ Q) :
    |(movingJ P Q:ℝ)| ≤ 512000*Real.sqrt ((movingJ P Q).den:ℝ) ∧
    Real.log (1+|(movingJ P Q:ℝ)|) ≤
      (1/2)*Real.log ((movingJ P Q).den:ℝ)+Real.log 512001 := by
  have hb : movingRoot P Q ≠ 0 := by unfold movingRoot; omega
  obtain ⟨c,hc,hden⟩ := moving_denominator P Q hcop (ne_of_gt hP) hb
  have hpNat : 1 ≤ P.natAbs := by
    have hp0 : P.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt hP)
    omega
  have hbNat : 1 ≤ (movingRoot P Q).natAbs := by
    have hb0 : (movingRoot P Q).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
    omega
  have hsizeInt : ((movingCore P Q).natAbs:ℤ) ≤ 5*(P.natAbs:ℤ) := by
    simpa [Int.natCast_natAbs,abs_of_pos hP,movingCore] using moving_size P Q hP hQ hQP
  have hsize : ((movingCore P Q).natAbs:ℝ) ≤ 5*(P.natAbs:ℝ) := by exact_mod_cast hsizeInt
  have hdenR : ((movingJ P Q).den:ℝ)*(2:ℝ)^c =
      ((movingRoot P Q).natAbs:ℝ)*(P.natAbs:ℝ)^2 := by exact_mod_cast hden.symm
  have hg : (2:ℝ)^c ≤ 4096 := by
    have hh : (2:ℕ)^c ≤ 2^12 := Nat.pow_le_pow_right (by norm_num) hc
    exact_mod_cast hh
  have hfrac := fraction_squared (64*(movingCore P Q)^3) (movingRoot P Q*P^2)
    (mul_ne_zero hb (pow_ne_zero 2 (ne_of_gt hP)))
  have hfrac' : (movingJ P Q:ℝ)^2*
      (((movingRoot P Q).natAbs:ℝ)*(P.natAbs:ℝ)^2)^2 =
      (64*((movingCore P Q).natAbs:ℝ)^3)^2 := by
    simpa [movingJ,Int.natAbs_mul,Int.natAbs_pow,Nat.cast_mul,Nat.cast_pow] using hfrac
  have hsq := moving_squared_budget (P.natAbs:ℝ) ((movingRoot P Q).natAbs:ℝ)
    ((movingCore P Q).natAbs:ℝ) (movingJ P Q:ℝ) ((movingJ P Q).den:ℝ) ((2:ℝ)^c)
    (by exact_mod_cast hpNat) (by exact_mod_cast hbNat) (by positivity) hg
    (by simpa only [abs_of_nonneg (show (0:ℝ) ≤ ((movingCore P Q).natAbs:ℝ) from Nat.cast_nonneg _)] using hsize) hdenR hfrac'
  exact sqrt_denominator_log _ _ (by exact_mod_cast (movingJ P Q).den_pos) hsq

/-- Full fixed-quotient half-discriminant estimate, without any real a band. -/
theorem fixed_denominator_budget (m n : ℤ) (hcop : IsCoprime m n)
    (hn : 0 < n) (hne : m^2 ≠ 4*n^2) :
    |(rationalJ0 m n:ℝ)| ≤ 512000*Real.sqrt ((rationalJ0 m n).den:ℝ) ∧
    Real.log (1+|(rationalJ0 m n:ℝ)|) ≤
      (1/2)*Real.log ((rationalJ0 m n).den:ℝ)+Real.log 512001 := by
  have hb : m^2-4*n^2 ≠ 0 := sub_ne_zero.mpr hne
  have hd : denominatorRoot0 m n ≠ 0 := mul_ne_zero (ne_of_gt hn) hb
  obtain ⟨c,hc,hden⟩ := reduced_denominator_identity m n hcop hd
  have hT0 : 0 ≤ m^2+12*n^2 := by positivity
  have hsizeInt : (((m^2+12*n^2).natAbs):ℤ) ≤ 5*((denominatorRoot0 m n).natAbs:ℤ) := by
    simp only [Int.natCast_natAbs,abs_of_nonneg hT0,denominatorRoot0,abs_mul,abs_of_pos hn]
    simpa only [mul_assoc] using fixed_size m n hn hne
  have hsize : ((m^2+12*n^2).natAbs:ℝ) ≤ 5*((denominatorRoot0 m n).natAbs:ℝ) := by exact_mod_cast hsizeInt
  have hdenR : ((denominatorRoot0 m n).natAbs:ℝ)^2 =
      ((rationalJ0 m n).den:ℝ)*(2:ℝ)^c := by exact_mod_cast hden
  have hg : (2:ℝ)^c ≤ 65536 := by
    have hh : (2:ℕ)^c ≤ 2^16 := Nat.pow_le_pow_right (by norm_num) hc
    exact_mod_cast hh
  have hfrac := fraction_equation (numerator0 m n) ((denominatorRoot0 m n)^2) (pow_ne_zero 2 hd)
  have hfrac' : (rationalJ0 m n:ℝ)*((denominatorRoot0 m n).natAbs:ℝ)^2 =
      16*((m^2+12*n^2).natAbs:ℝ)^3 := by
    simpa [rationalJ0,numerator0,Int.cast_natAbs,
      Int.cast_abs,abs_of_nonneg hT0,sq_abs] using hfrac
  have hsq := fixed_squared_budget ((m^2+12*n^2).natAbs:ℝ)
    ((denominatorRoot0 m n).natAbs:ℝ) (rationalJ0 m n:ℝ) ((rationalJ0 m n).den:ℝ)
    ((2:ℝ)^c) (by exact_mod_cast Int.natAbs_pos.mpr hd) (Nat.cast_nonneg _) hsize
    (by positivity) hg hdenR hfrac'
  exact sqrt_denominator_log _ _ (by exact_mod_cast (rationalJ0 m n).den_pos) hsq
end ArithCoh.Parshin.CianiFullThickness
