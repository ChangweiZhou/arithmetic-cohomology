import RequestProject.Parshin.PicardNodeWeierstrass.Separated
import RequestProject.Parshin.PicardNodeWeierstrass.JetConvergence
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardNodeWeierstrass
variable {A : Type*} [CommRing A]
lemma adic_smod_iff (I : Ideal A) (n : ℕ) (x y : A) :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule A A)] ↔ x-y ∈ I ^ n := by
  simp only [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top]
variable {R : Type*} [CommRing R] [IsLocalRing R]
/-- Coefficientwise construction of mixed-adic limits. Completeness of the
base ring is the only completeness hypothesis. -/
theorem coefficient_precomplete (π : R)
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R] :
    IsPrecomplete (IsLocalRing.maximalIdeal (PowerSeries R)) (PowerSeries R) := by
  classical
  let I := IsLocalRing.maximalIdeal R
  let J := IsLocalRing.maximalIdeal (PowerSeries R)
  apply isPrecomplete_iff.mpr
  intro f hf
  have hc : ∀ k : ℕ, ∃ l : R, ∀ n : ℕ,
      PowerSeries.coeff k (f (n+k+1)) ≡ l [SMOD (I ^ n • ⊤ : Submodule R R)] := by
    intro k
    apply IsPrecomplete.prec (inferInstance : IsPrecomplete I R)
    intro m n hmn
    apply (adic_smod_iff I m _ _).mpr
    rw [show I = Ideal.span {π} from hπ,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    have hd := (adic_smod_iff J (m+k+1) _ _).mp (hf (show m+k+1 ≤ n+k+1 by omega))
    simpa only [map_sub,Nat.add_assoc] using
      mixed_power_coeff_dvd π hπ m (k+1) k (by omega) _ (by simpa only [Nat.add_assoc] using hd)
  choose l hl using hc
  refine ⟨PowerSeries.mk l,?_⟩
  intro n
  apply (adic_smod_iff J n _ _).mpr
  have hsmall : f (2*n) - PowerSeries.mk l ∈ J ^ n := by
    apply mixed_power_mem_of_coeff_dvd π hπ n
    intro k hk
    have hkn : n+k+1 ≤ 2*n := by omega
    have hd := (adic_smod_iff J (n+k+1) _ _).mp (hf hkn)
    have hdiv : π ^ n ∣ PowerSeries.coeff k (f (n+k+1)-f (2*n)) :=
      mixed_power_coeff_dvd π hπ n (k+1) k (by omega) _ (by simpa only [Nat.add_assoc] using hd)
    have hlim := (adic_smod_iff I n _ _).mp (hl k n)
    rw [show I = Ideal.span {π} from hπ,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hlim
    have hh := dvd_sub hlim hdiv
    convert hh using 1 <;> simp only [map_sub,PowerSeries.coeff_mk] <;> ring
  have hstep := (adic_smod_iff J n _ _).mp (hf (show n ≤ 2*n by omega))
  simpa only [sub_add_sub_cancel] using (J ^ n).add_mem hstep hsmall
variable [IsDomain R] [IsPrincipalIdealRing R]
theorem coefficient_complete (π : R)
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] :
    IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries R)) (PowerSeries R) where
  toIsHausdorff := coefficient_adic_separated
  toIsPrecomplete := coefficient_precomplete π hπ
open PicardToricIntegration
/-- Domain of the actual completed node over a complete local PID, with no
coefficient-power-series completeness assumption. -/
theorem completed_node_domain_of_complete (π : R)
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (s : R) (hs : s ≠ 0) (hm : s ∈ IsLocalRing.maximalIdeal R) (hchar : (2 : R) ≠ 0) :
    IsDomain (SeriesNode s) := by
  letI := coefficient_complete π hπ
  exact completed_node_domain s hs hm hchar
/-- The generator of the principal maximal ideal is chosen internally. -/
theorem completed_node_domain_complete_local_pid
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (s : R) (hs : s ≠ 0) (hm : s ∈ IsLocalRing.maximalIdeal R) (hchar : (2 : R) ≠ 0) :
    IsDomain (SeriesNode s) :=
  completed_node_domain_of_complete
    (Submodule.IsPrincipal.generator (IsLocalRing.maximalIdeal R))
    (Ideal.span_singleton_generator _).symm s hs hm hchar
end ArithCoh.Parshin.PicardNodeWeierstrass
