import RequestProject.Parshin.PicardNodeWeierstrass.Distinguished
import RequestProject.Parshin.PicardInvariantNormalization2.IteratedSeries
import RequestProject.Parshin.PicardNodeQuadraticCoordinates.Quotient
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardNodeWeierstrass
open PicardToricIntegration PicardInvariantNormalization2 PicardNodeQuadraticCoordinates
variable {R : Type*} [CommRing R]
lemma pairExponent_eq_zero (m n : ℕ) : pairExponent m n = 0 ↔ m = 0 ∧ n = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun d => d 0) h, by simpa using congrArg (fun d => d 1) h⟩
  · rintro ⟨rfl,rfl⟩
    ext i
    fin_cases i <;> simp
lemma pairExponent_eq_single (m n : ℕ) (i : Fin 2) :
    pairExponent m n = Finsupp.single i 1 ↔
      m = (if i = 0 then 1 else 0) ∧ n = (if i = 1 then 1 else 0) := by
  constructor
  · intro h
    fin_cases i <;> constructor <;>
      first | simpa using congrArg (fun d => d 0) h | simpa using congrArg (fun d => d 1) h
  · intro h
    ext j
    fin_cases i <;> fin_cases j <;> simp_all
lemma iterate_C (r : R) :
    iteratedSeriesRingEquiv (MvPowerSeries.C r : BivariateSeries R) =
      PowerSeries.C (PowerSeries.C r) := by
  ext n m
  change PowerSeries.coeff m (PowerSeries.coeff n (iterateSeries (MvPowerSeries.C r : BivariateSeries R))) = _
  simp only [iterate_coeff,MvPowerSeries.coeff_C,pairExponent_eq_zero,PowerSeries.coeff_C]
  by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [hn,hm,PowerSeries.coeff_C]
lemma iterate_X_zero :
    iteratedSeriesRingEquiv (MvPowerSeries.X 0 : BivariateSeries R) =
      PowerSeries.C PowerSeries.X := by
  ext n m
  change PowerSeries.coeff m (PowerSeries.coeff n (iterateSeries (MvPowerSeries.X 0 : BivariateSeries R))) = _
  simp only [iterate_coeff,MvPowerSeries.coeff_X,pairExponent_eq_single,PowerSeries.coeff_C]
  by_cases hn : n = 0 <;> by_cases hm : m = 1 <;> simp [hn,hm,PowerSeries.coeff_X]
lemma iterate_X_one :
    iteratedSeriesRingEquiv (MvPowerSeries.X 1 : BivariateSeries R) = PowerSeries.X := by
  ext n m
  change PowerSeries.coeff m (PowerSeries.coeff n (iterateSeries (MvPowerSeries.X 1 : BivariateSeries R))) = _
  simp only [iterate_coeff,MvPowerSeries.coeff_X,pairExponent_eq_single,PowerSeries.coeff_X]
  by_cases hn : n = 1 <;> by_cases hm : m = 0 <;> simp [hn,hm,PowerSeries.coeff_one]
lemma iterate_quadratic (s : R) :
    iteratedSeriesRingEquiv (quadraticEquation s) =
      (integralNodePolynomial s : PowerSeries (PowerSeries R)) := by
  simp [quadraticEquation,integralNodePolynomial,iterate_X_zero,iterate_X_one,iterate_C]
def quadratic_iterated_equiv (s : R) : QuadraticFormalNode s ≃+*
    PowerSeries (PowerSeries R) ⧸ Ideal.span {(integralNodePolynomial s : PowerSeries (PowerSeries R))} :=
  Ideal.quotientEquiv _ _ iteratedSeriesRingEquiv (by
    rw [Ideal.map_span,Set.image_singleton]
    change Ideal.span {_} = Ideal.span {iteratedSeriesRingEquiv (quadraticEquation s)}
    rw [iterate_quadratic])
variable [IsDomain R] [IsLocalRing R] [IsPrincipalIdealRing R]
/-- The completed node is a domain once coefficient-ring adic completeness is
produced. This theorem does not assert that missing completeness instance. -/
theorem completed_node_domain (s : R) (hs : s ≠ 0)
    (hm : s ∈ IsLocalRing.maximalIdeal R) (hchar : (2 : R) ≠ 0)
    [IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries R)) (PowerSeries R)] :
    IsDomain (SeriesNode s) := by
  letI := iterated_quadratic_domain s hs hm hchar
  exact ((node_quadratic_equiv s).toRingEquiv.trans (quadratic_iterated_equiv s)).injective.isDomain _
end ArithCoh.Parshin.PicardNodeWeierstrass
