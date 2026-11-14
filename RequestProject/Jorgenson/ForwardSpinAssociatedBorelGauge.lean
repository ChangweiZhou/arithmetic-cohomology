module

public import RequestProject.Jorgenson.ForwardSpinAssociatedSections
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalAreaPushforward
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalExactTwoSheets
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

/-!
# J09d3b3a: an ACTUAL BOREL gauge for the original 2-sheeted elliptic covering

The original elliptic base B=C/(Z+tau*Z) and three true physical
double covers X_c=C/Lambda_c were constructed INDEPENDENTLY.
Their exact x/y/diagonal period matrices on the real two-torus are

  x: (u,v) -> (2u,v),
  y: (u,v) -> (u,2v),
  diagonal: (u,v) -> (2u+v,v).

They have exact kernel {0,delta} and genuinely distinct deck sheets.

The earlier source could choose a physical lift over every base point
by Classical.choice, but that choice is NOT known measurable; it
CANNOT be used to construct a geometric L2 spin-section Hilbert
space. Here a measurable choice is constructed EXPLICITLY using
Mathlib's genuine BOREL measurable equivalence

  AddCircle 1 equiv measurable Ico 0 1.

Let r(u) be the real half-open-interval representative of u. The
two-fold circle section u -> [r(u)/2] is BOREL and doubles to u.
The actual three period matrices are then split by
  x        sigma(u,v) = (half(u), v)
  y        sigma(u,v) = (u, half(v))
  diagonal sigma(u,v) = (half(u-v), v).

This gives a PROVEN measurable RIGHT INVERSE sigma_c : B -> X_c
of the ORIGINAL physical covering. It is not asserted continuous:
a nontrivial connected double covering has NO continuous global
section. From the exact deck kernel the sign

  chi_c(x) = +1 if x=sigma_c(pi(x)), else -1

is BOREL, has modulus one, and obeys chi_c(x+delta)=-chi_c(x).

This is the indispensable geometric Borel-gauge input for actual
measurable sections, with no ungrounded measurable choice and
no target Quillen/Hilbert value installed by definition.

CRITICAL MEASURE FACT: a measurable selector of a TWO-SHEET finite
cover occupies ONE HALF, not zero, of the normalized covering area.
Evaluation of arbitrary L2 representatives along sigma_c is legitimate
only AFTER proving that this selector has the correct measure class,
and proving well-definedness modulo almost-everywhere equality.
A later geometric L2 equivalence must supply those proofs.

No Lean/Lake builds, tests, CI/Actions or new branch.
All source declarations are UNCOMPILED proof candidates.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance originalBorelGaugePhysicalMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinPhysicalCover c a b hb) := borel _

local instance originalBorelGaugePhysicalBorel
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinPhysicalCover c a b hb) := ⟨rfl⟩

local instance originalBorelGaugeBaseMeasurable
    (a b : ℝ) (hb : b ≠ 0) :
    MeasurableSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := borel _

local instance originalBorelGaugeBaseBorel
    (a b : ℝ) (hb : b ≠ 0) :
    BorelSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := ⟨rfl⟩

local instance originalBorelGaugePhysicalSecondCountable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    SecondCountableTopology (OriginalSpinPhysicalCover c a b hb) :=
  (originalCoverPhysicalQuotientHomeomorph c a b hb).isEmbedding.secondCountableTopology

local instance originalBorelGaugePhysicalT2
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    T2Space (OriginalSpinPhysicalCover c a b hb) :=
  (originalCoverPhysicalQuotientHomeomorph c a b hb).symm.t2Space

/-- The half-open INTERVAL real representative of the genuine
unit additive circle, via Mathlib's Borel equivalence. This is
not an arbitrary quotient representative selected by Choice. -/
noncomputable def originalSpinCircleBorelRepresentative
    (u : UnitAddCircle) : ℝ :=
  ((AddCircle.measurableEquivIco (1 : ℝ) 0) u).val

theorem originalSpinCircleBorelRepresentative_measurable :
    Measurable originalSpinCircleBorelRepresentative := by
  unfold originalSpinCircleBorelRepresentative
  exact measurable_subtype_coe.comp
    (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

/-- The genuine Borel real representative projects back to the
EXACT same additive-circle class. -/
theorem originalSpinCircleBorelRepresentative_lifts
    (u : UnitAddCircle) :
    ((originalSpinCircleBorelRepresentative u : ℝ) :
      UnitAddCircle) = u := by
  have h := (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply u
  change ((originalSpinCircleBorelRepresentative u : ℝ) :
    UnitAddCircle) = u at h
  exact h

/-- A BOREL section of the ORIGINAL circumference-one circle
doubling map, constructed by halving its ACTUAL interval
representative, not via a discontinuous global branch. -/
noncomputable def originalSpinBorelCircleHalf
    (u : UnitAddCircle) : UnitAddCircle :=
  (((originalSpinCircleBorelRepresentative u / 2 : ℝ) :
    UnitAddCircle))

theorem originalSpinBorelCircleHalf_measurable :
    Measurable originalSpinBorelCircleHalf := by
  unfold originalSpinBorelCircleHalf
  exact AddCircle.measurable_mk'.comp
    (originalSpinCircleBorelRepresentative_measurable.div_const 2)

theorem originalSpinBorelCircleHalf_double
    (u : UnitAddCircle) :
    (2 : ℕ) • originalSpinBorelCircleHalf u = u := by
  unfold originalSpinBorelCircleHalf
  rw [← AddCircle.coe_nsmul]
  have hreal : (2 : ℕ) •
      (originalSpinCircleBorelRepresentative u / 2) =
      originalSpinCircleBorelRepresentative u := by
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [hreal]
  exact originalSpinCircleBorelRepresentative_lifts u

/-- EXPLICIT Borel splitting of the real primitive-period matrix
of the ACTUAL original x/y/diagonal index-two complex covering.
For the sheared diagonal case use half(u-v), NOT half(u). -/
noncomputable def originalSpinBorelCoverCoordinates
    (c : SpinDoubleCoverKind) (q : UnitAddTorus (Fin 2)) :
    UnitAddTorus (Fin 2) :=
  match c with
  | .x => ![originalSpinBorelCircleHalf (q 0), q 1]
  | .y => ![q 0, originalSpinBorelCircleHalf (q 1)]
  | .diagonal =>
      ![originalSpinBorelCircleHalf (q 0-q 1), q 1]

theorem originalSpinBorelCoverCoordinates_measurable
    (c : SpinDoubleCoverKind) :
    Measurable (originalSpinBorelCoverCoordinates c) := by
  cases c with
  | x =>
      apply measurable_pi_iff.mpr
      intro i
      fin_cases i
      · exact originalSpinBorelCircleHalf_measurable.comp
          (measurable_pi_apply 0)
      · exact measurable_pi_apply 1
  | y =>
      apply measurable_pi_iff.mpr
      intro i
      fin_cases i
      · exact measurable_pi_apply 0
      · exact originalSpinBorelCircleHalf_measurable.comp
          (measurable_pi_apply 1)
  | diagonal =>
      apply measurable_pi_iff.mpr
      intro i
      fin_cases i
      · exact originalSpinBorelCircleHalf_measurable.comp
          ((measurable_pi_apply 0).sub (measurable_pi_apply 1))
      · exact measurable_pi_apply 1

/-- The Borel coordinate section RIGHT INVERTS the genuine
ORIGINAL primitive-period index-two covering homomorphism,
with the diagonal shear handled explicitly. -/
theorem originalSpinBorelCoverCoordinates_right_inv
    (c : SpinDoubleCoverKind)
    (q : UnitAddTorus (Fin 2)) :
    originalCoverToBaseTorusHom c
      (originalSpinBorelCoverCoordinates c q) = q := by
  cases c with
  | x =>
      funext i
      fin_cases i
      · exact originalSpinBorelCircleHalf_double (q 0)
      · rfl
  | y =>
      funext i
      fin_cases i
      · rfl
      · exact originalSpinBorelCircleHalf_double (q 1)
  | diagonal =>
      funext i
      fin_cases i
      · change (2 : ℕ) • originalSpinBorelCircleHalf
          (q 0-q 1) + q 1 = q 0
        rw [originalSpinBorelCircleHalf_double]
        exact sub_add_cancel (q 0) (q 1)
      · rfl

/-- Measurable geometric global covering lift from the
ORIGINAL complex elliptic base B to the ORIGINAL physical
complex-period quotient X_c, constructed from the ACTUAL
two independently proved quotient homeomorphisms and the
explicit Borel primitive-period section above. -/
noncomputable def originalSpinBorelPhysicalLift
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    OriginalSpinPhysicalCover c a b hb :=
  (originalCoverPhysicalQuotientHomeomorph c a b hb).symm
    (originalSpinBorelCoverCoordinates c
      (flatComplexQuotientHomeomorph a b hb.ne' y))

theorem originalSpinBorelPhysicalLift_measurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Measurable (originalSpinBorelPhysicalLift c a b hb) :=
  (originalCoverPhysicalQuotientHomeomorph c a b hb).symm.continuous.measurable.comp
    ((originalSpinBorelCoverCoordinates_measurable c).comp
      (flatComplexQuotientHomeomorph a b hb.ne').continuous.measurable)

/-- This literal Borel lift is a TRUE right inverse of
the original complex quotient double cover, not merely
of a convenient Fourier index map. -/
theorem originalSpinBorelPhysicalLift_over
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    originalCoverPhysicalToBaseHom c a b hb
      (originalSpinBorelPhysicalLift c a b hb y) = y := by
  apply (flatComplexQuotientHomeomorph a b hb.ne').injective
  have hphys : ∀ q, originalCoverPhysicalQuotientEquiv c a b hb
      ((originalCoverPhysicalQuotientHomeomorph c a b hb).symm q) = q :=
    fun q => (originalCoverPhysicalQuotientHomeomorph c a b hb).apply_symm_apply q
  have hflat : ∀ q, flatComplexQuotientHomeomorph a b hb.ne'
      ((flatComplexQuotientEquiv a b hb.ne').symm q) = q :=
    fun q => (flatComplexQuotientEquiv a b hb.ne').apply_symm_apply q
  change flatComplexQuotientHomeomorph a b hb.ne'
      ((flatComplexQuotientEquiv a b hb.ne').symm
        (originalCoverToBaseTorusHom c
          (originalCoverPhysicalQuotientEquiv c a b hb
            ((originalCoverPhysicalQuotientHomeomorph c a b hb).symm
              (originalSpinBorelCoverCoordinates c
                (flatComplexQuotientHomeomorph a b hb.ne' y)))))) =
    flatComplexQuotientHomeomorph a b hb.ne' y
  rw [hphys, hflat]
  exact originalSpinBorelCoverCoordinates_right_inv c _

open Classical in
/-- Original 2-sheeted physical-cover BOREL sheet character.
The chosen sheet has sign +1; the OTHER REAL geometric deck
sheet has sign -1. It is independent of any Fourier basis. -/
noncomputable def originalSpinBorelDeckSign
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) : ℂ :=
  if x = originalSpinBorelPhysicalLift c a b hb
      (originalCoverPhysicalToBaseHom c a b hb x)
  then 1 else -1

theorem originalSpinBorelDeckSign_measurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Measurable (originalSpinBorelDeckSign c a b hb) := by
  classical
  have hset : MeasurableSet
    {x : OriginalSpinPhysicalCover c a b hb |
      x = originalSpinBorelPhysicalLift c a b hb
        (originalCoverPhysicalToBaseHom c a b hb x)} :=
    measurableSet_eq_fun measurable_id
      ((originalSpinBorelPhysicalLift_measurable c a b hb).comp
        (originalCoverPhysicalToBaseHom_continuous c a b hb).measurable)
  exact Measurable.ite hset measurable_const measurable_const

theorem originalSpinBorelDeckSign_at_lift
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    originalSpinBorelDeckSign c a b hb
      (originalSpinBorelPhysicalLift c a b hb y) = 1 := by
  simp [originalSpinBorelDeckSign,
    originalSpinBorelPhysicalLift_over]

theorem originalSpinBorelDeckSign_eq_one_or_neg_one
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) :
    originalSpinBorelDeckSign c a b hb x = 1 ∨
      originalSpinBorelDeckSign c a b hb x = -1 := by
  classical
  unfold originalSpinBorelDeckSign
  split_ifs <;> simp

/-- The Borel geometric sign CHANGES SIGN under the true
nontrivial physical deck translation, at EVERY cover point. -/
theorem originalSpinBorelDeckSign_deck_odd
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) :
    originalSpinBorelDeckSign c a b hb
      (x+originalCoverPhysicalDeckPoint c a b hb) =
      -originalSpinBorelDeckSign c a b hb x := by
  classical
  let P := originalCoverPhysicalToBaseHom c a b hb
  let σ := originalSpinBorelPhysicalLift c a b hb
  let d := originalCoverPhysicalDeckPoint c a b hb
  let y := P x
  have hP : P (x+d) = y :=
    originalCoverPhysicalToBase_deck_invariant c a b hb x
  by_cases hx : x = σ y
  · have hne : x+d ≠ σ y := by
      rw [hx]
      intro h
      have hd : d = 0 := by
        apply add_left_cancel (a := σ y)
        simpa only [add_zero] using h
      exact originalCoverPhysicalDeckPoint_ne_zero c a b hb hd
    have h1 : originalSpinBorelDeckSign c a b hb (x+d) = -1 := by
      unfold originalSpinBorelDeckSign
      rw [if_neg]
      change ¬ (x + d = σ (P (x + d)))
      rw [hP]
      exact hne
    have h2 : originalSpinBorelDeckSign c a b hb x = 1 := by
      unfold originalSpinBorelDeckSign
      rw [if_pos hx]
    rw [h1, h2]
  · have hdeck : x=σ y+d := by
      exact ((originalCoverPhysicalToBaseHom_fibre_exact
        c a b hb x (σ y)).mp
        (by rw [originalSpinBorelPhysicalLift_over])).resolve_left hx
    have hflip : x+d=σ y := by
      rw [hdeck,add_assoc,← two_nsmul,
        originalCoverPhysicalDeckPoint_two_nsmul,add_zero]
    have h1 : originalSpinBorelDeckSign c a b hb (x+d) = 1 := by
      unfold originalSpinBorelDeckSign
      rw [if_pos]
      change x + d = σ (P (x + d))
      rw [hP]
      exact hflip
    have h2 : originalSpinBorelDeckSign c a b hb x = -1 := by
      unfold originalSpinBorelDeckSign
      rw [if_neg hx]
    rw [h1, h2, neg_neg]

theorem originalSpinBorelDeckSign_sq_one
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) :
    (originalSpinBorelDeckSign c a b hb x)^2=1 := by
  rcases originalSpinBorelDeckSign_eq_one_or_neg_one c a b hb x with h | h
  · simp [h]
  · simp [h]

theorem originalSpinBorelDeckSign_norm_one
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) :
    ‖originalSpinBorelDeckSign c a b hb x‖ = 1 := by
  rcases originalSpinBorelDeckSign_eq_one_or_neg_one c a b hb x with h | h
  · simp [h]
  · simp [h]

end ArithCoh.Jorgenson.ForwardFlatTorus
