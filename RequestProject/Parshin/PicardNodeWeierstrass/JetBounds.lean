import RequestProject.Parshin.PicardNodeWeierstrass.AdicIdeal
import Mathlib.RingTheory.PowerSeries.Trunc
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardNodeWeierstrass
variable {R : Type*} [CommRing R] [IsLocalRing R]
/-- A mixed-adic power forces every coefficient in a fixed finite jet to be
π-adically small. This is one direction of the topology comparison. -/
theorem mixed_power_coeff_dvd (π : R)
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) (n m k : ℕ)
    (hk : k < m) (f : PowerSeries R)
    (hf : f ∈ IsLocalRing.maximalIdeal (PowerSeries R) ^ (n+m)) :
    π ^ n ∣ PowerSeries.coeff k f := by
  rw [maximalIdeal_series_principal π hπ] at hf
  have hf' := Ideal.sup_pow_add_le_pow_sup_pow
    (I := Ideal.span {PowerSeries.C π}) (J := Ideal.span {(PowerSeries.X : PowerSeries R)})
    (n := n) (m := m) hf
  rw [Ideal.span_singleton_pow,Ideal.span_singleton_pow] at hf'
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hf'
  have hb0 : PowerSeries.coeff k b = 0 :=
    (PowerSeries.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hb)) k hk
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp ha
  rw [← hab,map_add,hb0,add_zero,← hc,← map_pow,PowerSeries.coeff_mul_C]
  exact dvd_mul_left _ _
end ArithCoh.Parshin.PicardNodeWeierstrass
