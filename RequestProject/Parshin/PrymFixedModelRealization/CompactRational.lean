import RequestProject.Parshin.PrymDoubleConic.GlobalClosure
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.Polynomial

/-!
Homogeneous boundary normalization and compact metric estimates for rational
parameters in the fixed pencil. Compact projective sets are represented by
compact sets of their unit-length lifts; there is no global choice of sign.
The actual polynomial is the homogenization of the frozen boundary polynomial.
The metric input is a continuous positive ratio against O(3), not a bounded
height error and not a nonzero Petri section. Thus the statements include
both the hyperelliptic parameter 0 and infinity.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter
open scoped Topology

namespace ArithCoh.Parshin.PrymFixedModelRealization
open PrymDoubleConic

/-- Explicit evaluation of the actual binary homogenization. -/
def binaryHomogeneousValue (p : Polynomial ℤ) (degree : ℕ) (u v : ℝ) : ℝ :=
  ∑ ij ∈ Finset.antidiagonal degree, (p.coeff ij.1 : ℝ) * u^ij.1 * v^ij.2

theorem binaryHomogeneousValue_eq_eval (p : Polynomial ℤ) (degree : ℕ) (u v : ℝ) :
    binaryHomogeneousValue p degree u v =
      MvPolynomial.eval₂ (Int.castRingHom ℝ) ![u,v] (p.homogenize degree) := by
  classical
  simp [binaryHomogeneousValue, Polynomial.homogenize, MvPolynomial.eval₂_monomial,
    Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]

theorem binaryHomogeneousValue_scale (p : Polynomial ℤ) (degree : ℕ)
    (a u v : ℝ) :
    binaryHomogeneousValue p degree (a*u) (a*v) =
      a^degree * binaryHomogeneousValue p degree u v := by
  unfold binaryHomogeneousValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  have hd : ij.1 + ij.2 = degree := Finset.mem_antidiagonal.mp hij
  rw [mul_pow, mul_pow]
  calc
    (p.coeff ij.1 : ℝ) * (a^ij.1*u^ij.1) * (a^ij.2*v^ij.2) =
        a^(ij.1+ij.2) * ((p.coeff ij.1 : ℝ)*u^ij.1*v^ij.2) := by
      rw [pow_add]
      ring
    _ = _ := by rw [hd]

theorem binaryHomogeneousValue_continuous (p : Polynomial ℤ) (degree : ℕ) :
    Continuous (fun z : ℝ × ℝ => binaryHomogeneousValue p degree z.1 z.2) := by
  unfold binaryHomogeneousValue
  exact continuous_finset_sum _ fun ij _ =>
    (continuous_const.mul (continuous_fst.pow ij.1)).mul (continuous_snd.pow ij.2)

theorem binaryHomogeneousValue_affine (p : Polynomial ℤ) (degree : ℕ)
    (hd : p.natDegree ≤ degree) (u : ℝ) :
    binaryHomogeneousValue p degree u 1 = p.eval₂ (Int.castRingHom ℝ) u := by
  rw [binaryHomogeneousValue_eq_eval]
  exact Polynomial.eval₂_homogenize_of_eq_one hd _ _ (by simp)

theorem binaryHomogeneousValue_infinity (p : Polynomial ℤ) (degree : ℕ) :
    binaryHomogeneousValue p degree 1 0 = (p.coeff degree : ℝ) := by
  classical
  unfold binaryHomogeneousValue
  rw [Finset.sum_eq_single (degree,0)]
  · simp
  · intro ij hij hne
    have hd : ij.1 + ij.2 = degree := Finset.mem_antidiagonal.mp hij
    have hv : ij.2 ≠ 0 := by
      intro hzero
      apply hne
      ext <;> simp_all
    simp [zero_pow hv]
  · simp

/-- The full stable-boundary polynomial, without a plane-discriminant factor. -/
def boundaryHomogeneousPolynomial : MvPolynomial (Fin 2) ℤ :=
  boundaryPolynomial.homogenize 26

def boundaryHomogeneousValue (u v : ℝ) : ℝ :=
  binaryHomogeneousValue boundaryPolynomial 26 u v

theorem boundaryHomogeneousPolynomial_homogeneous :
    boundaryHomogeneousPolynomial.IsHomogeneous 26 :=
  Polynomial.isHomogeneous_homogenize _

theorem boundaryHomogeneousValue_eq_eval (u v : ℝ) :
    boundaryHomogeneousValue u v =
      MvPolynomial.eval₂ (Int.castRingHom ℝ) ![u,v] boundaryHomogeneousPolynomial :=
  binaryHomogeneousValue_eq_eval _ _ _ _

/-- Evaluation in the primitive integral frame of O(26). -/
def boundaryHomogeneousIntegerValue (u v : ℤ) : ℤ :=
  MvPolynomial.eval ![u,v] boundaryHomogeneousPolynomial

theorem boundaryHomogeneousIntegerValue_cast (u v : ℤ) :
    (boundaryHomogeneousIntegerValue u v : ℝ) =
      boundaryHomogeneousValue (u : ℝ) (v : ℝ) := by
  rw [boundaryHomogeneousValue_eq_eval]
  have h := MvPolynomial.eval₂_comp_left (Int.castRingHom ℝ)
    (RingHom.id ℤ) ![u,v] boundaryHomogeneousPolynomial
  have hg : (Int.castRingHom ℝ) ∘ ![u,v] = ![(u : ℝ),(v : ℝ)] := by
    funext i
    fin_cases i <;> rfl
  rw [hg] at h
  simpa only [boundaryHomogeneousIntegerValue, MvPolynomial.eval₂_id, RingHom.comp_id] using h

theorem boundaryHomogeneousValue_affine (u : ℝ) :
    boundaryHomogeneousValue u 1 = boundaryPolynomial.eval₂ (Int.castRingHom ℝ) u :=
  binaryHomogeneousValue_affine _ _ (by rw [boundaryPolynomial_natDegree]) _

theorem boundaryHomogeneousValue_zero :
    boundaryHomogeneousValue 0 1 = (-131769647919104 : ℝ) := by
  rw [boundaryHomogeneousValue_affine]
  have h := Polynomial.eval₂_at_apply (p := boundaryPolynomial) (Int.castRingHom ℝ) (0 : ℤ)
  simpa [boundaryPolynomial_zero] using h

theorem boundaryHomogeneousValue_infinity :
    boundaryHomogeneousValue 1 0 = (leading : ℝ) := by
  rw [boundaryHomogeneousValue, binaryHomogeneousValue_infinity]
  rw [← boundaryPolynomial_natDegree, Polynomial.coeff_natDegree,
    boundaryPolynomial_leadingCoeff]

theorem boundaryHomogeneousValue_zero_ne_zero : boundaryHomogeneousValue 0 1 ≠ 0 := by
  rw [boundaryHomogeneousValue_zero]
  norm_num

theorem boundaryHomogeneousValue_infinity_ne_zero : boundaryHomogeneousValue 1 0 ≠ 0 := by
  rw [boundaryHomogeneousValue_infinity]
  norm_num [leading]

theorem boundaryHomogeneousValue_scale (a u v : ℝ) :
    boundaryHomogeneousValue (a*u) (a*v) = a^26 * boundaryHomogeneousValue u v :=
  binaryHomogeneousValue_scale _ _ _ _ _

theorem boundaryHomogeneousValue_neg (u v : ℝ) :
    boundaryHomogeneousValue (-u) (-v) = boundaryHomogeneousValue u v := by
  have h := boundaryHomogeneousValue_scale (-1) u v
  norm_num at h
  simpa using h

theorem boundaryHomogeneousValue_continuous :
    Continuous (fun z : ℝ × ℝ => boundaryHomogeneousValue z.1 z.2) :=
  binaryHomogeneousValue_continuous _ _

/-- Euclidean length of an integral homogeneous representative. -/
def radialLength (u v : ℝ) : ℝ := Real.sqrt (u^2+v^2)

def fubiniStudyHeight (u v : ℝ) : ℝ := Real.log (radialLength u v)

def unitRepresentative (u v : ℝ) : ℝ × ℝ :=
  (u / radialLength u v, v / radialLength u v)

theorem radialLength_pos {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < radialLength u v := by
  apply Real.sqrt_pos.2
  rcases huv with hu | hv
  · have h : 0 < u^2 := sq_pos_of_ne_zero hu
    nlinarith [sq_nonneg v]
  · have h : 0 < v^2 := sq_pos_of_ne_zero hv
    nlinarith [sq_nonneg u]

theorem radialLength_sq (u v : ℝ) : (radialLength u v)^2 = u^2+v^2 :=
  Real.sq_sqrt (by positivity)

def maximumHeight (u v : ℝ) : ℝ := Real.log (max |u| |v|)

theorem radialLength_maximum_bounds (u v : ℝ) :
    max |u| |v| ≤ radialLength u v ∧
      radialLength u v ≤ Real.sqrt 2 * max |u| |v| := by
  let m := max |u| |v|
  have hm : 0 ≤ m := (abs_nonneg u).trans (le_max_left _ _)
  have hu : |u| ≤ m := le_max_left _ _
  have hv : |v| ≤ m := le_max_right _ _
  have ha : |u|^2 = u^2 := sq_abs u
  have hb : |v|^2 = v^2 := sq_abs v
  have hρ : 0 ≤ radialLength u v := Real.sqrt_nonneg _
  have hρsq := radialLength_sq u v
  have hmlower : m ≤ radialLength u v := by
    apply max_le
    · nlinarith [abs_nonneg u, sq_nonneg v]
    · nlinarith [abs_nonneg v, sq_nonneg u]
  have hu2 : u^2 ≤ m^2 := by nlinarith [abs_nonneg u]
  have hv2 : v^2 ≤ m^2 := by nlinarith [abs_nonneg v]
  have hsqrt : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hsqrt2 : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have hbound : (Real.sqrt 2*m)^2 = 2*m^2 := by rw [mul_pow,hsqrt2]
  have hprod : 0 ≤ Real.sqrt 2*m := mul_nonneg hsqrt hm
  exact ⟨hmlower, by nlinarith⟩

/-- The two usual logarithmic heights differ by at most half log 2. -/
theorem fubiniStudyHeight_maximum_error {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    0 ≤ fubiniStudyHeight u v-maximumHeight u v ∧
      fubiniStudyHeight u v-maximumHeight u v ≤ Real.log 2/2 := by
  have hm : 0 < max |u| |v| := by
    rcases huv with hu | hv
    · exact (abs_pos.mpr hu).trans_le (le_max_left _ _)
    · exact (abs_pos.mpr hv).trans_le (le_max_right _ _)
  obtain ⟨hlower,hupper⟩ := radialLength_maximum_bounds u v
  have hlow := Real.log_le_log hm hlower
  have hupp := Real.log_le_log (radialLength_pos huv) hupper
  rw [Real.log_mul (by positivity : Real.sqrt (2 : ℝ) ≠ 0) (ne_of_gt hm),
    Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hupp
  unfold fubiniStudyHeight maximumHeight
  constructor <;> linarith

theorem unitRepresentative_unit {u v : ℝ} (hρ : 0 < radialLength u v) :
    (unitRepresentative u v).1^2 + (unitRepresentative u v).2^2 = 1 := by
  unfold unitRepresentative
  rw [div_pow, div_pow, ← add_div, ← radialLength_sq u v]
  exact div_self (pow_ne_zero 2 (ne_of_gt hρ))

theorem radialLength_neg (u v : ℝ) : radialLength (-u) (-v) = radialLength u v := by
  simp [radialLength]

theorem fubiniStudyHeight_neg (u v : ℝ) :
    fubiniStudyHeight (-u) (-v) = fubiniStudyHeight u v := by
  rw [fubiniStudyHeight, radialLength_neg]
  rfl

theorem unitRepresentative_neg (u v : ℝ) :
    unitRepresentative (-u) (-v) =
      (-(unitRepresentative u v).1, -(unitRepresentative u v).2) := by
  simp [unitRepresentative, radialLength_neg, neg_div]

theorem boundaryHomogeneousValue_normalize {u v : ℝ} (hρ : 0 < radialLength u v) :
    boundaryHomogeneousValue u v = (radialLength u v)^26 *
      boundaryHomogeneousValue (unitRepresentative u v).1 (unitRepresentative u v).2 := by
  have h := boundaryHomogeneousValue_scale (radialLength u v)
    (u / radialLength u v) (v / radialLength u v)
  have hu : radialLength u v * (u / radialLength u v) = u := by
    field_simp [ne_of_gt hρ]
  have hv : radialLength u v * (v / radialLength u v) = v := by
    field_simp [ne_of_gt hρ]
  rw [hu,hv] at h
  exact h

theorem boundaryHomogeneousValue_log_normalize {u v : ℝ} (hρ : 0 < radialLength u v)
    (hP : boundaryHomogeneousValue (unitRepresentative u v).1
      (unitRepresentative u v).2 ≠ 0) :
    Real.log |boundaryHomogeneousValue u v| =
      26*fubiniStudyHeight u v +
      Real.log |boundaryHomogeneousValue (unitRepresentative u v).1
        (unitRepresentative u v).2| := by
  rw [boundaryHomogeneousValue_normalize hρ, abs_mul,
    abs_of_pos (pow_pos hρ 26), Real.log_mul (pow_ne_zero 26 (ne_of_gt hρ))
      (abs_ne_zero.mpr hP), Real.log_pow]
  rfl

/-- A compact set of unit lifts of a projective smooth parameter set. -/
structure CompactSmoothDirections where
  carrier : Set (ℝ × ℝ)
  compact : IsCompact carrier
  unit : ∀ z ∈ carrier, z.1^2+z.2^2=1
  boundary_nonzero : ∀ z ∈ carrier, boundaryHomogeneousValue z.1 z.2 ≠ 0

/-- Compactness extracts the bound; no bound is part of the structure. -/
theorem compact_on_abs_bound {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) :
    ∃ C : ℝ, ∀ x ∈ K, |f x| ≤ C := by
  classical
  by_cases hne : K.Nonempty
  · obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hne hf.abs
    exact ⟨|f x|, fun y hy => hmax hy⟩
  · refine ⟨0, ?_⟩
    intro x hx
    exact (hne ⟨x,hx⟩).elim

theorem compact_boundary_log_bound (K : CompactSmoothDirections) :
    ∃ C : ℝ, ∀ z ∈ K.carrier,
      |Real.log (|boundaryHomogeneousValue z.1 z.2|)| ≤ C := by
  apply compact_on_abs_bound K.compact
  exact boundaryHomogeneousValue_continuous.abs.continuousOn.log
    (fun z hz => abs_ne_zero.mpr (K.boundary_nonzero z hz))

theorem compact_boundary_height_error (K : CompactSmoothDirections) :
    ∃ C : ℝ, ∀ (u v : ℝ), 0 < radialLength u v →
      unitRepresentative u v ∈ K.carrier →
      |Real.log |boundaryHomogeneousValue u v| - 26*fubiniStudyHeight u v| ≤ C := by
  obtain ⟨C,hC⟩ := compact_boundary_log_bound K
  refine ⟨C, ?_⟩
  intro u v hρ hK
  rw [boundaryHomogeneousValue_log_normalize hρ (K.boundary_nonzero _ hK)]
  simpa using hC _ hK

/-- A metric ratio to the standard O(degree) metric in a primitive lattice
frame. It remains positive at 0 even though the Petri section vanishes. -/
def comparedPrimitiveNorm (degree : ℕ) (ratio : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ :=
  ratio (unitRepresentative u v) / (radialLength u v)^degree

def comparedPrimitiveHeight (finiteDiscrepancy : ℝ)
    (ratio : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ :=
  finiteDiscrepancy - Real.log (comparedPrimitiveNorm 3 ratio u v)

theorem comparedPrimitiveNorm_log (degree : ℕ) (ratio : ℝ × ℝ → ℝ)
    {u v : ℝ} (hρ : 0 < radialLength u v)
    (hRatio : 0 < ratio (unitRepresentative u v)) :
    Real.log (comparedPrimitiveNorm degree ratio u v) =
      Real.log (ratio (unitRepresentative u v)) - degree*fubiniStudyHeight u v := by
  rw [comparedPrimitiveNorm, Real.log_div (ne_of_gt hRatio)
    (pow_ne_zero degree (ne_of_gt hρ)), Real.log_pow]
  rfl

theorem comparedPrimitiveHeight_eq (finiteDiscrepancy : ℝ)
    (ratio : ℝ × ℝ → ℝ) {u v : ℝ} (hρ : 0 < radialLength u v)
    (hRatio : 0 < ratio (unitRepresentative u v)) :
    comparedPrimitiveHeight finiteDiscrepancy ratio u v =
      3*fubiniStudyHeight u v + finiteDiscrepancy -
        Real.log (ratio (unitRepresentative u v)) := by
  rw [comparedPrimitiveHeight, comparedPrimitiveNorm_log 3 ratio hρ hRatio]
  ring

/-- The actual line-metric ratio descends to projective parameters. -/
theorem comparedPrimitiveHeight_neg (finiteDiscrepancy : ℝ)
    (ratio : ℝ × ℝ → ℝ)
    (hEven : ∀ z, ratio (-z.1,-z.2) = ratio z) (u v : ℝ) :
    comparedPrimitiveHeight finiteDiscrepancy ratio (-u) (-v) =
      comparedPrimitiveHeight finiteDiscrepancy ratio u v := by
  simp only [comparedPrimitiveHeight, comparedPrimitiveNorm,
    unitRepresentative_neg, radialLength_neg, hEven]

theorem compact_metric_ratio_bound (K : CompactSmoothDirections)
    {ratio : ℝ × ℝ → ℝ} (hRatio : ContinuousOn ratio K.carrier)
    (hPositive : ∀ z ∈ K.carrier, 0 < ratio z) :
    ∃ C : ℝ, ∀ z ∈ K.carrier, |Real.log (ratio z)| ≤ C := by
  apply compact_on_abs_bound K.compact
  exact hRatio.log (fun z hz => (hPositive z hz).ne')

theorem compact_compared_height_error (K : CompactSmoothDirections)
    {ratio : ℝ × ℝ → ℝ} (hRatio : ContinuousOn ratio K.carrier)
    (hPositive : ∀ z ∈ K.carrier, 0 < ratio z) (Cfinite : ℝ) :
    ∃ C : ℝ, ∀ (u v finiteDiscrepancy : ℝ), 0 < radialLength u v →
      unitRepresentative u v ∈ K.carrier → |finiteDiscrepancy| ≤ Cfinite →
      |comparedPrimitiveHeight finiteDiscrepancy ratio u v -
        3*fubiniStudyHeight u v| ≤ C := by
  obtain ⟨Cmetric,hMetric⟩ := compact_metric_ratio_bound K hRatio hPositive
  refine ⟨Cfinite+Cmetric, ?_⟩
  intro u v finiteDiscrepancy hρ hK hFinite
  rw [comparedPrimitiveHeight_eq finiteDiscrepancy ratio hρ (hPositive _ hK)]
  have hm := hMetric _ hK
  obtain ⟨hlo,hhi⟩ := abs_le.mp hFinite
  obtain ⟨mlo,mhi⟩ := abs_le.mp hm
  apply abs_le.mpr
  constructor <;> linarith

/-- The primitive-lattice norm comparison and finite vertical masses are
composed with Noether. All height/boundary/W/slope errors are conclusions. -/
theorem compact_rational_noether_closure (K : CompactSmoothDirections)
    (ratio delta : ℝ × ℝ → ℝ)
    (hRatio : ContinuousOn ratio K.carrier)
    (hPositive : ∀ z ∈ K.carrier, 0 < ratio z)
    (hDelta : ContinuousOn delta K.carrier) (constant CfiniteH CfiniteD : ℝ) :
    ∃ CH CD CW CS : ℝ, ∀ (u v finiteH D W : ℝ), 0 < radialLength u v →
      unitRepresentative u v ∈ K.carrier →
      |finiteH| ≤ CfiniteH →
      |D-Real.log (|boundaryHomogeneousValue u v|)| ≤ CfiniteD →
      (12*comparedPrimitiveHeight finiteH ratio u v =
        W+D+delta (unitRepresentative u v)+constant) →
      |comparedPrimitiveHeight finiteH ratio u v-3*fubiniStudyHeight u v| ≤ CH ∧
      |D-26*fubiniStudyHeight u v| ≤ CD ∧
      |W-10*fubiniStudyHeight u v| ≤ CW ∧
      |W-(5/13 : ℝ)*D| ≤ CS := by
  obtain ⟨CH,hCH⟩ := compact_compared_height_error K hRatio hPositive CfiniteH
  obtain ⟨Cpol,hPol⟩ := compact_boundary_height_error K
  obtain ⟨Cdelta,hCdelta⟩ := compact_on_abs_bound K.compact hDelta
  let CD := CfiniteD+Cpol
  refine ⟨CH,CD,12*CH+CD+Cdelta+|constant|,
    12*CH+(18/13 : ℝ)*CD+Cdelta+|constant|, ?_⟩
  intro u v finiteH D W hρ hK hH hD hNoether
  have hh := hCH u v finiteH hρ hK hH
  have hp := hPol u v hρ hK
  have hd : |D-26*fubiniStudyHeight u v| ≤ CD := by
    obtain ⟨hdlo,hdhi⟩ := abs_le.mp hD
    obtain ⟨hplo,hphi⟩ := abs_le.mp hp
    apply abs_le.mpr
    constructor <;> dsimp [CD] <;> linarith
  have hdelta := hCdelta _ hK
  exact ⟨hh,hd,noether_fixed_family_error hNoether hh hd hdelta,
    noether_slope_error hNoether hh hd hdelta⟩

end ArithCoh.Parshin.PrymFixedModelRealization
