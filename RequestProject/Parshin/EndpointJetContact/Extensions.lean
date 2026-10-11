import RequestProject.Parshin.PetriContactNormalForm.ContactArcs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Span
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.EndpointJetContact

/-- The boundary ideal is insensitive to a lift differing by the smoothing parameter. -/
theorem boundary_ideal {R : Type*} [CommRing R] (s w b : R) :
    Ideal.span ({s, w+s*b} : Set R) = Ideal.span ({s,w} : Set R) := by
  exact Ideal.span_pair_add_mul_right b

/-- An actual polynomial coordinate automorphism removes the correction `w-s`.
This does not construct a geometric or completed multivariable chart. -/
def extensionShift {R : Type*} [CommRing R] (s : R) :
    Polynomial R ≃ₐ[R] Polynomial R := Polynomial.algEquivAevalXAddC (-s)

theorem extensionShift_coordinate {R : Type*} [CommRing R] (s : R) :
    extensionShift s Polynomial.X = Polynomial.X-Polynomial.C s := by
  simp [extensionShift, Polynomial.algEquivAevalXAddC,
    Polynomial.algEquivOfCompEqX, sub_eq_add_neg]

/-- Squaring the two node coordinates doubles the smoothing exponent. -/
theorem squared_node_relation {R : Type*} [CommRing R] (u v s : R)
    (h : u*v=s) : u^2*v^2=s^2 := by rw [← mul_pow, h]

/-- The simultaneous sign involution preserves the original node equation. -/
theorem sign_node_relation {R : Type*} [CommRing R] (u v s : R)
    (h : u*v=s) : (-u)*(-v)=s := by simpa using h

/-- An exact coordinate identity alone gives no contact bound along arbitrary arcs. -/
theorem extension_cancellation {R : Type*} [CommRing R] (s t : R) :
    (s+t)-s=t := by ring

/-- The stronger unit-normalized boundary ideal comparison. -/
theorem boundary_ideal_unit {R : Type*} [CommRing R] (s w b : R) (a : Rˣ) :
    Ideal.span ({s, (a:R)*w+s*b} : Set R) = Ideal.span ({s,w} : Set R) := by
  rw [boundary_ideal]
  ext z
  rw [Ideal.mem_span_pair, Ideal.mem_span_pair]
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨x,y*(a:R), by rw [← h]; ring⟩
  · rintro ⟨x,y,h⟩
    refine ⟨x,y*(↑(a⁻¹):R), ?_⟩
    simpa [mul_assoc] using h

/-- An actual power-series arc has fixed smoothing order one but arbitrary
contact order N after the correction w-s. -/
theorem deep_extension_arc {k : Type*} [Field k] (N : ℕ) (hN : 1 < N) :
    PowerSeries.order (PowerSeries.X : PowerSeries k) = 1 ∧
    PowerSeries.order ((PowerSeries.X : PowerSeries k)+PowerSeries.X^N) = 1 ∧
    PowerSeries.order (((PowerSeries.X : PowerSeries k)+PowerSeries.X^N)-
      PowerSeries.X) = N := by
  have hn : (1:ℕ∞) < (N:ℕ∞) := by exact_mod_cast hN
  refine ⟨PowerSeries.order_X, ?_, ?_⟩
  · rw [PowerSeries.order_add_of_order_ne]
    · simp only [PowerSeries.order_X, PowerSeries.order_X_pow]
      exact min_eq_left (le_of_lt hn)
    · simp only [PowerSeries.order_X, PowerSeries.order_X_pow]
      exact ne_of_lt hn
  · simpa using (PowerSeries.order_X_pow (R := k) N)

/-- Order information determined by the boundary congruence is precisely
truncated at the smoothing order. -/
theorem truncated_extension_order {k : Type*} [Field k]
    (s w b : PowerSeries k) (a : (PowerSeries k)ˣ) :
    min s.order (((a:PowerSeries k)*w+s*b).order) = min s.order w.order := by
  have lower (s w b : PowerSeries k) (a : (PowerSeries k)ˣ) :
      min s.order w.order ≤ ((a:PowerSeries k)*w+s*b).order := by
    apply le_trans _ (PowerSeries.min_order_le_order_add _ _)
    rw [PowerSeries.order_mul, PetriContactNormalForm.unit_series_order,
      zero_add, PowerSeries.order_mul]
    exact le_min (min_le_right _ _) (le_trans (min_le_left _ _) (le_self_add))
  apply le_antisymm
  · have h := lower s ((a:PowerSeries k)*w+s*b)
        (-((↑(a⁻¹):PowerSeries k)*b)) a⁻¹
    have eqn : (↑(a⁻¹):PowerSeries k)*((a:PowerSeries k)*w+s*b)+
        s*(-((↑(a⁻¹):PowerSeries k)*b))=w := by
      calc
        _ = ((↑(a⁻¹):PowerSeries k)*(a:PowerSeries k))*w := by ring
        _ = w := by simp
    rw [eqn] at h
    exact le_min (min_le_left _ _) h
  · exact le_min (min_le_left _ _) (lower s w b a)

/-- Exact vanishing on w=0 and a unit transverse derivative force h=w*unit
in a genuine one-variable formal-series ring over an arbitrary coefficient ring.
Producing these hypotheses from an equivariant geometric family is separate. -/
theorem transverse_unit_factor {R : Type*} [CommRing R] (h : PowerSeries R)
    (hzero : PowerSeries.constantCoeff h=0)
    (hone : IsUnit (PowerSeries.coeff 1 h)) :
    ∃ u : (PowerSeries R)ˣ, h=PowerSeries.X*(u:PowerSeries R) := by
  obtain ⟨q,hq⟩ := PowerSeries.X_dvd_iff.mpr hzero
  have hq0 : IsUnit (PowerSeries.constantCoeff q) := by
    rw [hq, PowerSeries.coeff_one_mul] at hone
    simpa using hone
  obtain ⟨u,hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr hq0
  exact ⟨u, by rw [hu]; exact hq⟩

end ArithCoh.Parshin.EndpointJetContact
