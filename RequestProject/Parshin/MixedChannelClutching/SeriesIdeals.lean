import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic

/-! Algebra of the reviewed clutching normal form. These are genuine power
series ideals. The geometric incidence map is not constructed in this file. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.MixedChannelClutching
open PowerSeries
variable {A : Type*} [CommRing A]

def raw (l w : A) : Ideal (PowerSeries A) := Ideal.span {X*C l, X^2*C w}
def once (l w : A) : Ideal (PowerSeries A) := Ideal.span {C l, X*C w}
def horizontal (l w : A) : Ideal (PowerSeries A) := Ideal.span {C l, C w}

/-- All-order normalization from vanishing on the whole coordinate slice,
not just vanishing at the central point. -/
theorem slice_normalization (F : PowerSeries A)
    (hzero : constantCoeff F = 0) (htangent : IsUnit (coeff 1 F)) :
    ∃ U : (PowerSeries A)ˣ, F = X*(U : PowerSeries A) := by
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr hzero
  have hc : coeff 1 F = constantCoeff u := by
    rw [hu]
    simpa using coeff_succ_X_mul 0 u
  have hunit : IsUnit u := isUnit_iff_constantCoeff.mpr (hc ▸ htangent)
  exact ⟨hunit.unit, by rw [hunit.unit_spec]; exact hu⟩

theorem first_colon (l w : A) (f : PowerSeries A) :
    X*f ∈ raw l w ↔ f ∈ once l w := by
  simp only [raw, once, Ideal.mem_span_pair]
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a,b, X_mul_injective ?_⟩
    calc
      X*(a*C l+b*(X*C w)) = a*(X*C l)+b*(X^2*C w) := by ring
      _ = X*f := h
  · rintro ⟨a,b,h⟩
    refine ⟨a,b,?_⟩
    calc
      a*(X*C l)+b*(X^2*C w) = X*(a*C l+b*(X*C w)) := by ring
      _ = X*f := by rw [h]

/-- Multiplication by the smoothing variable remains injective modulo the
horizontal ideal: no regularity is merely asserted as a structure field. -/
theorem horizontal_regular (l w : A) (f : PowerSeries A) :
    X*f ∈ horizontal l w ↔ f ∈ horizontal l w := by
  simp only [horizontal, Ideal.mem_span_pair]
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨mk (fun n => coeff (n+1) a),mk (fun n => coeff (n+1) b),?_⟩
    ext n
    have hn := congrArg (coeff (n+1)) h
    simpa [coeff_mul_C,coeff_succ_X_mul] using hn
  · rintro ⟨a,b,h⟩
    refine ⟨X*a,X*b,?_⟩
    calc
      (X*a)*C l+(X*b)*C w = X*(a*C l+b*C w) := by ring
      _ = X*f := by rw [h]

variable [IsDomain A]
/-- The second smoothing division is a separate operation. -/
theorem second_colon (l w : A) (hl : l ≠ 0) (f : PowerSeries A) :
    X*f ∈ once l w ↔ f ∈ horizontal l w := by
  simp only [once, horizontal, Ideal.mem_span_pair]
  constructor
  · rintro ⟨a,b,h⟩
    have hc := congrArg constantCoeff h
    have ha : constantCoeff a = 0 := by
      have hz : constantCoeff a*l=0 := by simpa using hc
      exact (mul_eq_zero.mp hz).resolve_right hl
    obtain ⟨a',ha'⟩ := X_dvd_iff.mpr ha
    refine ⟨a',b,X_mul_injective ?_⟩
    calc
      X*(a'*C l+b*C w) = a*C l+b*(X*C w) := by rw [ha']; ring
      _ = X*f := h
  · rintro ⟨a,b,h⟩
    refine ⟨X*a,b,?_⟩
    calc
      (X*a)*C l+b*(X*C w) = X*(a*C l+b*C w) := by ring
      _ = X*f := by rw [h]

theorem two_colons (l w : A) (hl : l ≠ 0) (f : PowerSeries A) :
    X^2*f ∈ raw l w ↔ f ∈ horizontal l w := by
  rw [show X^2*f=X*(X*f) by ring,first_colon,second_colon l w hl]

/-- Full saturation, with arbitrary exponent, of the raw two-generator ideal. -/
theorem saturation (l w : A) (hl : l ≠ 0) (f : PowerSeries A) :
    (∃ n : ℕ, X^n*f ∈ raw l w) ↔ f ∈ horizontal l w := by
  constructor
  · rintro ⟨n,hn⟩
    have hsub : raw l w ≤ horizontal l w := by
      apply Ideal.span_le.mpr
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl|hz
      · exact (horizontal l w).mul_mem_left X (Ideal.subset_span (by simp [horizontal]))
      · have he : z=X^2*C w := Set.mem_singleton_iff.mp hz
        rw [he]
        exact (horizontal l w).mul_mem_left (X^2) (Ideal.subset_span (by simp [horizontal]))
    have hh := hsub hn
    clear hn hsub
    induction n with
    | zero => simpa using hh
    | succ n ih =>
      apply ih
      apply (horizontal_regular l w (X^n*f)).mp
      simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hh
  · intro hf
    exact ⟨2,(two_colons l w hl f).mpr hf⟩

/-- The horizontal generator is absent from the raw ideal on the boundary. -/
theorem raw_not_horizontal (l w : A) (hw : w ≠ 0) :
    C w ∉ raw l w := by
  intro h
  obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp h
  have hc := congrArg constantCoeff h
  simp only [map_add,map_mul,map_pow,constantCoeff_X,constantCoeff_C,
    mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero] at hc
  exact hw hc.symm
/-- Concrete completed three-parameter ring: outer s, middle lambda,
inner w. This instantiates regularity rather than assuming it. -/
theorem completed_three_parameter_saturation
    (f : PowerSeries (PowerSeries (PowerSeries A))) :
    (∃ n : ℕ, X^n*f ∈ raw (X : PowerSeries (PowerSeries A))
      (C (X : PowerSeries A))) ↔
      f ∈ horizontal (X : PowerSeries (PowerSeries A)) (C (X : PowerSeries A)) := by
  exact saturation _ _ (by simp) f

/-- One division is strictly less than saturation in the actual completed
parameter ring. The horizontal attachment generator is still missing. -/
theorem completed_once_not_saturated :
    C (C (X : PowerSeries A)) ∉ once (X : PowerSeries (PowerSeries A))
      (C (X : PowerSeries A)) := by
  intro h
  obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp h
  have hc := congrArg (fun F => constantCoeff (constantCoeff F)) h
  have hz : (0 : PowerSeries A)=X := by simpa using hc
  exact X_ne_zero hz.symm

/-- Multiplication by an actual arithmetic unit preserves the ideal. -/
theorem pair_unit_invariant (a b : A) (u : Aˣ) :
    Ideal.span ({a,b*(u:A)} : Set A)=Ideal.span ({a,b} : Set A) := by
  ext x
  simp only [Ideal.mem_span_pair]
  constructor
  · rintro ⟨c,d,h⟩
    exact ⟨c,d*(u:A),by simpa [mul_assoc,mul_comm,mul_left_comm] using h⟩
  · rintro ⟨c,d,h⟩
    refine ⟨c,d*((u⁻¹:Aˣ):A),?_⟩
    calc
      c*a+(d*((u⁻¹:Aˣ):A))*(b*(u:A)) = c*a+d*b := by
        have hu : ((u⁻¹:Aˣ):A)*(u:A)=1 := by simp
        calc
          _ = c*a+(d*b)*(((u⁻¹:Aˣ):A)*(u:A)) := by ring
          _ = _ := by rw [hu]; simp
      _ = x := h
end ArithCoh.Parshin.MixedChannelClutching

#print axioms ArithCoh.Parshin.MixedChannelClutching.slice_normalization
#print axioms ArithCoh.Parshin.MixedChannelClutching.first_colon
#print axioms ArithCoh.Parshin.MixedChannelClutching.horizontal_regular
#print axioms ArithCoh.Parshin.MixedChannelClutching.second_colon
#print axioms ArithCoh.Parshin.MixedChannelClutching.two_colons
#print axioms ArithCoh.Parshin.MixedChannelClutching.saturation
#print axioms ArithCoh.Parshin.MixedChannelClutching.raw_not_horizontal
#print axioms ArithCoh.Parshin.MixedChannelClutching.completed_three_parameter_saturation
#print axioms ArithCoh.Parshin.MixedChannelClutching.pair_unit_invariant

#print axioms ArithCoh.Parshin.MixedChannelClutching.completed_once_not_saturated
