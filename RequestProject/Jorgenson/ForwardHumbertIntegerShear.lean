module

public import RequestProject.Jorgenson.ForwardHumbertShiftParity

/-!
# Full integer-half-shear theta factorization

The actual double series with quadratic form
  B m² + (-B+r) mn + ((B+D)/4) n²
is absolutely summable when Im B, Im D > 0. Splitting the second
integer index by parity and applying Fubini gives theta3(B)theta3(D)
plus theta2(B)theta2(D) for even r, and no odd-sector term for odd r.

This supplies the infinite-series producer; it does not assert that
the periods of any particular compact curve have these coordinates.
UNCOMPILED CANDIDATE until accompanied by focused kernel receipts.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardHumbert

/-- The literal shifted genus-two exponential summand. -/
def integerShiftThetaTerm (B D : ℂ) (r : ℤ) (p : ℤ × ℤ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I *
    integerShiftQuadratic B D r p.1 p.2)

/-- The full two-dimensional theta sum, rather than a finite truncation. -/
def integerShiftTheta (B D : ℂ) (r : ℤ) : ℂ :=
  ∑' p : ℤ × ℤ, integerShiftThetaTerm B D r p

/-- The shear changes each term by its exact integral parity phase. -/
theorem integerShiftThetaTerm_phase (B D : ℂ) (r : ℤ) (p : ℤ × ℤ) :
    integerShiftThetaTerm B D r p =
      adaptedThetaTerm B D p * (-1 : ℂ) ^ (r * p.1 * p.2) := by
  unfold integerShiftThetaTerm integerShiftQuadratic adaptedThetaTerm
  rw [mul_add, Complex.exp_add]
  congr 1
  convert exp_piI_integer (r * p.1 * p.2) using 1 <;> push_cast <;> ring

/-- Every integer shear preserves the absolute Gaussian majorant. -/
theorem integerShiftThetaTerm_norm (B D : ℂ) (r : ℤ) (p : ℤ × ℤ) :
    ‖integerShiftThetaTerm B D r p‖ = ‖adaptedThetaTerm B D p‖ := by
  rw [integerShiftThetaTerm_phase, norm_mul, norm_zpow]
  simp

/-- An even normal index has trivial phase for any integer shear. -/
theorem integerShiftThetaTerm_even (B D : ℂ) (r l k : ℤ) :
    integerShiftThetaTerm B D r (l + k, 2 * k) =
      oneThetaThreeTerm B l * oneThetaThreeTerm D k := by
  rw [integerShiftThetaTerm_phase]
  have hp : Even (r * (l + k) * (2 * k)) :=
    ⟨r * (l + k) * k, by ring⟩
  rw [neg_one_zpow_eq_ite, if_pos hp, mul_one]
  exact adaptedThetaTerm_even B D l k

/-- An even shear has trivial phase on every lattice point. -/
theorem integerShiftThetaTerm_of_even (B D : ℂ) (r : ℤ)
    (hr : Even r) (p : ℤ × ℤ) :
    integerShiftThetaTerm B D r p = adaptedThetaTerm B D p := by
  rw [integerShiftThetaTerm_phase]
  have hp : Even (r * p.1 * p.2) := (hr.mul_right p.1).mul_right p.2
  rw [neg_one_zpow_eq_ite, if_pos hp, mul_one]

/-- Both parity sectors are absolutely summable, also for odd shear. -/
theorem integerShiftTheta_sector_summable (B D : ℂ) (r : ℤ)
    (hB : 0 < B.im) (hD : 0 < D.im) :
    Summable (fun p : ℤ × ℤ =>
      integerShiftThetaTerm B D r (parityLatticeEquiv (Sum.inl p))) ∧
    Summable (fun p : ℤ × ℤ =>
      integerShiftThetaTerm B D r (parityLatticeEquiv (Sum.inr p))) := by
  constructor
  · apply (even_product_summable B D hB hD).norm.of_norm_bounded
    rintro ⟨l, k⟩
    rw [parityLatticeEquiv_even, integerShiftThetaTerm_even]
  · apply (odd_product_summable B D hB hD).norm.of_norm_bounded
    rintro ⟨l, k⟩
    rw [integerShiftThetaTerm_norm, parityLatticeEquiv_odd,
      adaptedThetaTerm_odd]

/-- Absolute convergence of the original, unreindexed genus-two series. -/
theorem integerShiftTheta_summable (B D : ℂ) (r : ℤ)
    (hB : 0 < B.im) (hD : 0 < D.im) :
    Summable (integerShiftThetaTerm B D r) := by
  obtain ⟨he, ho⟩ := integerShiftTheta_sector_summable B D r hB hD
  apply parityLatticeEquiv.summable_iff.mp
  exact Summable.sum _ he ho

/-- Splitting the full sum is justified by convergence of both sectors. -/
theorem integerShiftTheta_tsum_sectors (B D : ℂ) (r : ℤ)
    (hB : 0 < B.im) (hD : 0 < D.im) :
    integerShiftTheta B D r =
      (∑' p : ℤ × ℤ,
        integerShiftThetaTerm B D r (parityLatticeEquiv (Sum.inl p))) +
      (∑' p : ℤ × ℤ,
        integerShiftThetaTerm B D r (parityLatticeEquiv (Sum.inr p))) := by
  obtain ⟨he, ho⟩ := integerShiftTheta_sector_summable B D r hB hD
  unfold integerShiftTheta
  rw [← Equiv.tsum_eq parityLatticeEquiv]
  exact he.tsum_sum ho

/-- The entire odd sector, not merely each formal layer, vanishes.
Absolute convergence legitimizes swapping the two lattice coordinates
and the passage from the double sum to iterated sums. -/
theorem integerShiftTheta_odd_sector_zero (B D : ℂ) (r : ℤ)
    (hB : 0 < B.im) (hD : 0 < D.im) (hr : Odd r) :
    (∑' p : ℤ × ℤ,
      integerShiftThetaTerm B D r (parityLatticeEquiv (Sum.inr p))) = 0 := by
  have ho := (integerShiftTheta_sector_summable B D r hB hD).2
  calc
    _ = ∑' p : ℤ × ℤ,
        integerShiftThetaTerm B D r
          (parityLatticeEquiv (Sum.inr p.swap)) := by
      exact (Equiv.tsum_eq (Equiv.prodComm ℤ ℤ) _).symm
    _ = ∑' j : ℤ, ∑' l : ℤ, shiftedOddLayer B D r j l := by
      exact ho.prod_symm.tsum_prod
    _ = 0 := by simp_rw [shiftedOddLayer_tsum_zero B D r _ hr]; simp

/-- Every even shear gives the complete unshifted theta factorization. -/
theorem integerShiftTheta_factorization_even (B D : ℂ) (r : ℤ)
    (hB : 0 < B.im) (hD : 0 < D.im) (hr : Even r) :
    integerShiftTheta B D r =
      (∑' n : ℤ, oneThetaThreeTerm B n) *
        (∑' n : ℤ, oneThetaThreeTerm D n) +
      (∑' n : ℤ, oneThetaTwoTerm B n) *
        (∑' n : ℤ, oneThetaTwoTerm D n) := by
  have h : integerShiftTheta B D r = adaptedTheta B D := by
    apply tsum_congr
    exact integerShiftThetaTerm_of_even B D r hr
  rw [h]
  exact adaptedTheta_tsum_factorization B D hB hD

/-- For odd shear, only the theta3 product survives in the full sum. -/
theorem integerShiftTheta_factorization_odd (B D : ℂ) (r : ℤ)
    (hB : 0 < B.im) (hD : 0 < D.im) (hr : Odd r) :
    integerShiftTheta B D r =
      (∑' n : ℤ, oneThetaThreeTerm B n) *
        (∑' n : ℤ, oneThetaThreeTerm D n) := by
  rw [integerShiftTheta_tsum_sectors B D r hB hD,
    integerShiftTheta_odd_sector_zero B D r hB hD hr, add_zero]
  calc
    _ = ∑' p : ℤ × ℤ,
        oneThetaThreeTerm B p.1 * oneThetaThreeTerm D p.2 := by
      apply tsum_congr
      rintro ⟨l, k⟩
      rw [parityLatticeEquiv_even, integerShiftThetaTerm_even]
    _ = _ := (tsum_mul_tsum_of_summable_norm
      (oneThetaThree_summable B hB).norm
      (oneThetaThree_summable D hD).norm).symm

/-- A single theorem for all integer shears, with parity kept explicit. -/
theorem integerShiftTheta_factorization (B D : ℂ) (r : ℤ)
    (hB : 0 < B.im) (hD : 0 < D.im) :
    integerShiftTheta B D r =
      (∑' n : ℤ, oneThetaThreeTerm B n) *
        (∑' n : ℤ, oneThetaThreeTerm D n) +
      if Even r then
        (∑' n : ℤ, oneThetaTwoTerm B n) *
          (∑' n : ℤ, oneThetaTwoTerm D n)
      else 0 := by
  by_cases hr : Even r
  · rw [if_pos hr]
    exact integerShiftTheta_factorization_even B D r hB hD hr
  · rw [if_neg hr, add_zero]
    exact integerShiftTheta_factorization_odd B D r hB hD
      (Int.not_even_iff_odd.mp hr)

/-- The endpoint in Mathlib's actual Jacobi theta functions. -/
theorem integerShiftTheta_jacobi_factorization (B D : ℂ) (r : ℤ)
    (hB : 0 < B.im) (hD : 0 < D.im) :
    integerShiftTheta B D r =
      jacobiTheta₂ 0 B * jacobiTheta₂ 0 D +
      if Even r then
        (Complex.exp ((Real.pi : ℂ) * Complex.I * B / 4) *
          jacobiTheta₂ (B / 2) B) *
        (Complex.exp ((Real.pi : ℂ) * Complex.I * D / 4) *
          jacobiTheta₂ (D / 2) D)
      else 0 := by
  rw [integerShiftTheta_factorization B D r hB hD,
    oneThetaThree_tsum_jacobi B, oneThetaThree_tsum_jacobi D,
    oneThetaTwo_tsum_jacobi B, oneThetaTwo_tsum_jacobi D]

end ArithCoh.Jorgenson.ForwardHumbert
