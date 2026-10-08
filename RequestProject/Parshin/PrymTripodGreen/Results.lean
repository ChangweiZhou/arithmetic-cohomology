import RequestProject.Parshin.PrymTripodGreen.Theta
import RequestProject.Parshin.PrymTripodGreen.Tau
import RequestProject.Parshin.PrymTripodGreen.BaseTripod

/-! Exact network consequences for the genus-three tripod and its degree64
graph. No geometric cover, Quillen metric or global BMY estimate is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTripodGreen
open PrymCoverDiagnostics

def graphToBaseVertex : TripodVertex → BaseVertex
  | Sum.inl _ => none
  | Sum.inr (i,_) => some i

def graphLocalDegree : TripodVertex → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 4

theorem graphMap_source (e : TripodEdge) :
    graphToBaseVertex (tripodSource e) = baseSrc e.1 := rfl

theorem graphMap_target (e : TripodEdge) :
    graphToBaseVertex (tripodTarget e) = baseDst e.1 := rfl

def incidentDirectionCount (v : TripodVertex) (i : Fin 3) : ℕ :=
  (Finset.univ.filter (fun e : TripodEdge => e.1 = i ∧
    (tripodSource e = v ∨ tripodTarget e = v))).card

/-- Local harmonicity is checked from the actual incidence and projection
fibres, including the tail degree four. -/
theorem graphMap_harmonic : ∀ v : TripodVertex, ∀ i : Fin 3,
    incidentDirectionCount v i = graphLocalDegree v *
      (if graphToBaseVertex v = none ∨ graphToBaseVertex v = some i then 1 else 0) := by
  decide +kernel

theorem graphMap_degree : ∀ v : BaseVertex,
    (∑ w : TripodVertex, if graphToBaseVertex w = v then graphLocalDegree w else 0) = 64 := by
  decide +kernel

theorem canonicalWeight_pullback (v : TripodVertex) :
    tripodCanonicalWeight v = graphLocalDegree v := by
  cases v <;> rfl

theorem graphGenus_unramified : tripodWeightedGenus = 64 * (baseWeightedGenus - 1) + 1 := by
  rw [tripod_weighted_genus, baseWeightedGenus_value]

def coverDelta (ell : Fin 3 → ℝ) : ℝ := ∑ e : TripodEdge, tripodLengths ell e

theorem coverDelta_eq (ell : Fin 3 → ℝ) : coverDelta ell = 64 * baseDelta ell := by
  simp [coverDelta, baseDelta, tripodLengths, Fintype.sum_prod_type,
    Fintype.card_fin, Finset.mul_sum]

/-- The general-genus electrical expression uses genus129, not the
genus-three coefficient. Its admissible-measure identity is a separate
standard foundation; this definition retains the actual solved data. -/
def coverElectricalEpsilon (ell : Fin 3 → ℝ) (y : TripodDeck) : ℝ :=
  (512/129) * tripodTau ell y + actualtripodTheta ell / 258

theorem coverElectricalEpsilon_eq_closed (ell : Fin 3 → ℝ)
    (hell : ∀ i, 0 < ell i) (y : TripodDeck) :
    coverElectricalEpsilon ell y = tripodClosedEpsilon (ell 0) (ell 1) (ell 2) := by
  rw [coverElectricalEpsilon, tripodTau_eq_closed ell hell y,
    actualtripodTheta_eq_closed ell hell, tripodClosedEpsilon]

def networkDefect (ell : Fin 3 → ℝ) (y : TripodDeck) : ℝ :=
  coverDelta ell + coverElectricalEpsilon ell y -
    64 * (baseDelta ell + baseElectricalEpsilon ell)

/-- The old closed rational expression is now a consequence of the actual
base and cover networks, not a hypothesis about their invariants. -/
theorem networkDefect_eq_closed (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i)
    (y : TripodDeck) :
    networkDefect ell y = tripodClosedDefect (ell 0) (ell 1) (ell 2) := by
  rw [networkDefect, coverDelta_eq, coverElectricalEpsilon_eq_closed ell hell y,
    baseElectricalEpsilon_value ell hell]
  unfold baseDelta tripodClosedDefect
  simp only [Fin.sum_univ_three]
  ring

/-- Sharp negative defect for every positive length vector of this explicit
112-vertex graph. Only edge positivity is assumed. -/
theorem networkDefect_sharp_upper (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i)
    (y : TripodDeck) : networkDefect ell y ≤ -(1244/43) * baseDelta ell := by
  rw [networkDefect_eq_closed ell hell y]
  simpa only [baseDelta, Fin.sum_univ_three] using
    tripod_closed_defect_upper (hell 0) (hell 1) (hell 2)

theorem networkDefect_neg (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i)
    (y : TripodDeck) : networkDefect ell y < 0 := by
  rw [networkDefect_eq_closed ell hell y, tripod_closed_defect_eq_rational
    (hell 0) (hell 1) (hell 2)]
  exact tripod_rational_defect_neg (hell 0) (hell 1) (hell 2)

theorem networkDefect_equal_lengths (ell : ℝ) (hell : 0 < ell) (y : TripodDeck) :
    networkDefect (fun _ => ell) y = -(3732/43) * ell := by
  rw [networkDefect_eq_closed _ (fun _ => hell) y,
    tripod_closed_defect_eq_rational hell hell hell,
    tripod_rational_defect_equal_lengths hell.ne']

/-- The exact loss away from the sharp bound is the previously proved
nonnegative sum of squares, now attached to the actual network. -/
theorem networkDefect_gap (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i)
    (y : TripodDeck) :
    networkDefect ell y + (1244/43) * baseDelta ell =
      -12 * tripodSOS (ell 0) (ell 1) (ell 2) /
        (43 * tripodDenominator (ell 0) (ell 1) (ell 2)) := by
  rw [networkDefect_eq_closed ell hell y,
    tripod_closed_defect_eq_rational (hell 0) (hell 1) (hell 2)]
  have hp := tripod_polynomial_sos (ell 0) (ell 1) (ell 2)
  have he : tripodPolynomial (ell 0) (ell 1) (ell 2) =
      (311/4) * (ell 0 + ell 1 + ell 2) *
        tripodDenominator (ell 0) (ell 1) (ell 2) +
      (3/4) * tripodSOS (ell 0) (ell 1) (ell 2) := by linarith
  have hd := tripod_denominator_pos (hell 0) (hell 1) (hell 2)
  unfold tripodRationalDefect baseDelta
  rw [he]
  simp only [Fin.sum_univ_three]
  field_simp [hd.ne']
  ring

theorem tripodSOS_zero_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    tripodSOS a b c = 0 ↔ a = b ∧ b = c := by
  constructor
  · intro h
    have h1 : 0 ≤ tripodS1 a b c := by unfold tripodS1; positivity
    have h2 : 0 ≤ tripodS2 a b c := by unfold tripodS2; positivity
    have h3 : 0 ≤ tripodS3 a b c := by unfold tripodS3; positivity
    have h4 : 0 ≤ tripodS4 a b c := by unfold tripodS4; positivity
    have hrest : 0 ≤ 55 * tripodS1 a b c + 110 * a * b * c * tripodS2 a b c +
        15 * tripodS3 a b c := by positivity
    have hcoef : 0 < 58 * a * b * c := by positivity
    have h4le : tripodS4 a b c ≤ 0 := by
      unfold tripodSOS at h
      nlinarith
    have h4zero : tripodS4 a b c = 0 := le_antisymm h4le h4
    unfold tripodS4 at h4zero
    have hab : c * (a-b)^2 ≤ 0 := by
      nlinarith [mul_nonneg hb.le (sq_nonneg (a-c)),
        mul_nonneg ha.le (sq_nonneg (b-c))]
    have hbc : a * (b-c)^2 ≤ 0 := by
      nlinarith [mul_nonneg hc.le (sq_nonneg (a-b)),
        mul_nonneg hb.le (sq_nonneg (a-c))]
    have hab0 : (a-b)^2 ≤ 0 := le_of_mul_le_mul_left (by simpa using hab) hc
    have hbc0 : (b-c)^2 ≤ 0 := le_of_mul_le_mul_left (by simpa using hbc) ha
    constructor <;> nlinarith
  · rintro ⟨rfl,rfl⟩
    simp [tripodSOS, tripodS1, tripodS2, tripodS3, tripodS4]

/-- Among positive tripod lengths, equality in the sharp electrical bound
holds exactly on the equal-length ray. -/
theorem networkDefect_sharp_equality_iff (ell : Fin 3 → ℝ)
    (hell : ∀ i, 0 < ell i) (y : TripodDeck) :
    networkDefect ell y = -(1244/43) * baseDelta ell ↔
      ell 0 = ell 1 ∧ ell 1 = ell 2 := by
  have hd : 43 * tripodDenominator (ell 0) (ell 1) (ell 2) ≠ 0 :=
    mul_ne_zero (by norm_num) (tripod_denominator_pos (hell 0) (hell 1) (hell 2)).ne'
  calc
    _ ↔ networkDefect ell y + (1244/43) * baseDelta ell = 0 := by
      constructor <;> intro h <;> linarith
    _ ↔ -12 * tripodSOS (ell 0) (ell 1) (ell 2) /
        (43 * tripodDenominator (ell 0) (ell 1) (ell 2)) = 0 := by
      rw [networkDefect_gap ell hell y]
    _ ↔ tripodSOS (ell 0) (ell 1) (ell 2) = 0 := by
      simp [div_eq_zero_iff, mul_eq_zero, hd]
    _ ↔ _ := tripodSOS_zero_iff (hell 0) (hell 1) (hell 2)

/-- The resulting tau does not depend on the chosen central reference. -/
theorem tripodTau_reference_independent (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i)
    (y z : TripodDeck) : tripodTau ell y = tripodTau ell z := by
  rw [tripodTau_eq_closed ell hell y, tripodTau_eq_closed ell hell z]

end ArithCoh.Parshin.PrymTripodGreen
