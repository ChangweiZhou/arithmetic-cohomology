import RequestProject.Parshin.PicardNodeWeierstrass.JetBounds
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardNodeWeierstrass
variable {R : Type*} [CommRing R] [IsLocalRing R]
/-- Finite-jet π-adic smallness implies mixed-adic smallness; coefficients
above the jet need no divisibility condition. -/
theorem mixed_power_mem_of_coeff_dvd (π : R)
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) (n : ℕ) (f : PowerSeries R)
    (hf : ∀ k < n, π ^ n ∣ PowerSeries.coeff k f) :
    f ∈ IsLocalRing.maximalIdeal (PowerSeries R) ^ n := by
  let J := IsLocalRing.maximalIdeal (PowerSeries R)
  have hx : PowerSeries.X ∈ J := by
    apply (maximalIdeal_series_mem _).mpr
    rw [PowerSeries.constantCoeff_X]
    exact Ideal.zero_mem _
  have hp : PowerSeries.C π ∈ J := by
    apply (maximalIdeal_series_mem _).mpr
    rw [PowerSeries.constantCoeff_C,hπ]
    exact Ideal.mem_span_singleton_self _
  have ht : (PowerSeries.trunc n f : PowerSeries R) ∈ J ^ n := by
    rw [PowerSeries.trunc_apply,Nat.Ico_zero_eq_range]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply,map_sum]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_monomial,PowerSeries.monomial_eq_C_mul_X_pow]
    apply Ideal.sum_mem
    intro k hk
    obtain ⟨a,ha⟩ := hf k (Finset.mem_range.mp hk)
    rw [ha,map_mul,map_pow]
    exact (J ^ n).mul_mem_right _ ((J ^ n).mul_mem_right _ (Ideal.pow_mem_pow hp n))
  rw [PowerSeries.eq_shift_mul_X_pow_add_trunc n f]
  exact (J ^ n).add_mem ((J ^ n).mul_mem_left _ (Ideal.pow_mem_pow hx n)) ht
end ArithCoh.Parshin.PicardNodeWeierstrass
