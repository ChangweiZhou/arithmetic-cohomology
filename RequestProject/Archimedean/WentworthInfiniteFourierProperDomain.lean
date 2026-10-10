module

public import RequestProject.Archimedean.WentworthInfiniteFourierUnbounded

set_option autoImplicit false

/-!
# Properness of Wentworth's infinite Fourier graph domain

An operator may be unbounded on its natural graph domain; to demonstrate
the domain is *strictly smaller* than all square-summable Fourier data
requires an explicit input witnessing this fact.

For t>0, choose f_n=exp(-n*t). Its squared coefficients form a convergent
geometric series. But E_t f is the constant sequence 1, which is not
square-summable. Thus this honest unbounded Fourier continuation cannot
be typed as a total ℓ² → ℓ² operator at positive t.

This remains the exterior-disk diagonal benchmark, not the frequency-
mixing harmonic continuation on an arbitrary compact Riemann surface.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthFourierDomain

/-- The explicit geometric preimage of the (non-ℓ²) constant sequence
is itself square-summable when t>0. -/
theorem outward_one_squareSummable (t : ℝ) (ht : 0 < t) :
    SquareSummable (outward t (fun _ : ℕ => (1 : ℝ))) := by
  have hq0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hq1 : Real.exp (-t) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hq2_le : (Real.exp (-t))^2 ≤ Real.exp (-t) := by
    have hp := mul_nonneg hq0 (sub_nonneg.mpr hq1.le)
    nlinarith
  have hq2 : (Real.exp (-t))^2 < 1 := lt_of_le_of_lt hq2_le hq1
  have hs : Summable (fun n : ℕ => ((Real.exp (-t))^2)^n) :=
    summable_geometric_of_lt_one (sq_nonneg _) hq2
  have heq (n : ℕ) :
      (outward t (fun _ : ℕ => (1 : ℝ)) n)^2 =
        ((Real.exp (-t))^2)^n := by
    have hrn :
        Real.exp (-((n : ℝ) * t)) = (Real.exp (-t))^n := by
      rw [show -((n : ℝ) * t) = (n : ℝ) * (-t) by ring,
        Real.exp_nat_mul]
    change (Real.exp (-((n : ℝ) * t)) * 1)^2 =
      ((Real.exp (-t))^2)^n
    rw [mul_one, hrn]
    calc
      ((Real.exp (-t))^n)^2 = (Real.exp (-t))^(n * 2) :=
        (pow_mul _ _ _).symm
      _ = (Real.exp (-t))^(2 * n) := by rw [Nat.mul_comm]
      _ = ((Real.exp (-t))^2)^n := pow_mul _ _ _
  exact hs.congr fun n => (heq n).symm

/-- The inward continuation of the geometric square-summable input
is literally the constant sequence 1 and therefore is NOT in ℓ². -/
theorem outward_one_not_inward_domain (t : ℝ) :
    ¬ InwardDomain t (outward t (fun _ : ℕ => (1 : ℝ))) := by
  intro h
  have hconst : SquareSummable (fun _ : ℕ => (1 : ℝ)) := by
    simpa only [InwardDomain, inward_outward] using h
  have hsum : Summable (fun _ : ℕ => (1 : ℝ)) := by
    simpa only [SquareSummable, one_pow] using hconst
  have hbad : (1 : ℝ) = 0 := by
    simpa only [summable_const_iff] using hsum
  norm_num at hbad

/-- A fully explicit proof that the domain of the infinite diagonal
harmonic continuation is proper for every positive inward time. -/
theorem inward_domain_proper (t : ℝ) (ht : 0 < t) :
    ∃ f : ℕ → ℝ, SquareSummable f ∧ ¬ InwardDomain t f :=
  ⟨outward t (fun _ : ℕ => (1 : ℝ)),
    outward_one_squareSummable t ht, outward_one_not_inward_domain t⟩

end ArithCoh.Archimedean.WentworthFourierDomain

end
