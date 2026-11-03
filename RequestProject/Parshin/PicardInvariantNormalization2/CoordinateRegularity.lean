import RequestProject.Parshin.PicardInvariantNormalization2.BaseInjection
import Mathlib.Algebra.Regular.Pow
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardInvariantNormalization2
open MvPowerSeries PicardToricIntegration
variable {R : Type*} [CommRing R]

/-- Every formal variable is left regular even over a nonreduced coefficient ring. -/
lemma formal_X_regular (i:Fin 2) : IsLeftRegular (X i:BivariateSeries R) := by
  intro a b h
  ext d
  have hh := congrArg (coeff (Finsupp.single i 1+d)) h
  simpa only [X,coeff_add_monomial_mul,one_mul] using hh

lemma formal_X_divides_uv (i:Fin 2) : (X i:BivariateSeries R) ∣ X 0*X 1 := by
  fin_cases i
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _

/-- Saturation of the defining ideal by either coordinate is derived from
coefficient cancellation; no quotient domain premise is supplied. -/
lemma node_ideal_coordinate_saturated (s:R) (hs:IsLeftRegular s) (i:Fin 2)
    (p:BivariateSeries R)
    (hp : X i*p ∈ Ideal.span {seriesNodeEquation s}) :
    p ∈ Ideal.span {seriesNodeEquation s} := by
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hp
  have hdiv : (X i:BivariateSeries R) ∣ C s*a := by
    have he : C s*a=(X 0*X 1)*a-X i*p := by
      rw [←ha]
      unfold seriesNodeEquation
      ring
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_left (formal_X_divides_uv i) a) (dvd_mul_right _ _)
  have hda : (X i:BivariateSeries R) ∣ a := by
    apply X_dvd_iff.mpr
    intro d hd
    have hc := X_dvd_iff.mp hdiv d hd
    rw [coeff_C_mul] at hc
    apply hs
    simpa only [mul_zero] using hc
  obtain ⟨b,hb⟩ := hda
  have he : p=b*seriesNodeEquation s := by
    apply formal_X_regular i
    calc
      X i*p=a*seriesNodeEquation s := ha.symm
      _ = X i*(b*seriesNodeEquation s) := by rw [hb]; ring
  exact Ideal.mem_span_singleton'.mpr ⟨b,he.symm⟩

/-- The actual coordinate in the completed quotient is a nonzerodivisor. -/
theorem completed_coordinate_regular (s:R) (hs:IsLeftRegular s) (i:Fin 2) :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.span {seriesNodeEquation s}) (X i)) := by
  have hz : ∀ p:SeriesNode s,
      Ideal.Quotient.mk _ (X i)*p=0 → p=0 := by
    intro p hp
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective p
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply node_ideal_coordinate_saturated s hs i
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [map_mul] using hp
  intro a b h
  apply sub_eq_zero.mp
  apply hz
  dsimp only at h
  rw [mul_sub,h,sub_self]

theorem seriesU_regular (s:R) (hs:IsLeftRegular s) : IsLeftRegular (seriesU s) :=
  completed_coordinate_regular s hs 0

theorem seriesV_regular (s:R) (hs:IsLeftRegular s) : IsLeftRegular (seriesV s) :=
  completed_coordinate_regular s hs 1

/-- In particular, every nonzero DVR/domain parameter supplies the regularity
premise automatically; target quotient normality is not assumed. -/
theorem domain_node_coordinates_regular [IsDomain R] (s:R) (hs:s ≠ 0) :
    IsLeftRegular (seriesU s) ∧ IsLeftRegular (seriesV s) := by
  have hr : IsLeftRegular s := fun _ _ h => mul_left_cancel₀ hs h
  exact ⟨seriesU_regular s hr,seriesV_regular s hr⟩
/-- The defining hypersurface equation is itself a nonzerodivisor in the
actual ambient formal-series ring over a domain, for nonzero s. -/
theorem node_equation_regular [IsDomain R] (s:R) (hs:s ≠ 0) :
    IsLeftRegular (seriesNodeEquation s) := by
  have hc : coeff 0 (seriesNodeEquation s)= -s := by
    rw [seriesNodeEquation,map_sub,coeff_zero_X_mul,coeff_zero_C,zero_sub]
  have hn : seriesNodeEquation s ≠ 0 := by
    intro h
    have hh := congrArg (coeff 0) h
    rw [hc,map_zero] at hh
    exact hs (neg_eq_zero.mp hh)
  exact fun _ _ h => mul_left_cancel₀ hn h
end ArithCoh.Parshin.PicardInvariantNormalization2
