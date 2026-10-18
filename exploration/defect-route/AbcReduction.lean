import ArithmeticEnvelope
import Iut.Implication.Corollary23
import Iut.Tripod.GeneralPosition
import Iut.Tripod.ClassicalAbc
import Iut.Anabelian.GenuineEtale

/-!
# ABC from a uniform comparison on selected point-indexed data

This exploratory module changes no existing theorem. It proves a conditional
reduction: a uniform quadratic allowance in the arithmetic-envelope comparison
is harmless for ABC. It does not prove the comparison.

The witness joins the chosen prime and the comparison for the same data bundle.
Its prime bounds, degree bound, omitted-height bound, certificate, and
different/conductor matching are the arithmetic facts already proved for the
canonical Legendre construction. The new Diophantine requirement is
`comparison`. The witness may be any bundle with the stated certificate and
point matching; it is not forced to equal the canonical constructed bundle.
No assertion is required for all local theories or all primes.
For each fixed compact set and degree, the constants must be uniform in the
point, the selected prime, and its torsion field.
-/

namespace Iut.DefectRoute

universe u v w

open Real

variable {T : Genl.HeightTheory}
variable {AG : AnabelianGeometry.{u}} {TG : TemperedGeometry AG}

/-- A joint numerical witness for a point. The arithmetic fields are supplied
by the existing selected-prime Legendre construction; the envelope comparison
with a uniform `C` remains a hypothesis. The bundle's prime is `X.ℓ`. -/
structure SelectedArithmeticWitness {K : T.CBS} {d : ℕ}
    (I : Corollary22Inputs T K d) (C : ℝ) (x : T.Pt T.tripod) where
  X : Corollary312VariantData.{u, v} AG TG
  inv : Theorem110Invariants X
  cert : Theorem110Certificate inv
  comparison : inv.ArithmeticComparison (C * (X.ℓ : ℝ) ^ 2)
  prime_lower : Real.sqrt (I.h x) ≤ (X.ℓ : ℝ)
  prime_upper : (X.ℓ : ℝ) ≤
    10 * deltaBound d * Real.sqrt (I.h x) * Real.log (2 * deltaBound d * I.h x)
  degree_bound : X.dmod ≤ d
  height_comparison : I.h x ≤ X.qPilot.logQ + I.B +
    6 * (Real.sqrt (I.h x) * Real.log (2 * deltaBound d * I.h x))
  different_match : T.logDiff T.tripod x = inv.logDtpd
  conductor_bound : inv.logFtpd ≤ T.logCond T.tripod x

/-- Only high-height points outside the existing finite core-exception set
need a comparison. `C,H` are chosen before the point and prime. -/
def UniformSelectedComparison
    (I : ∀ (K : T.CBS) (d : ℕ), Corollary22Inputs T K d) : Prop :=
  ∀ (K : T.CBS) (d : ℕ), 1 ≤ d → ∃ C : ℝ, 0 ≤ C ∧ ∃ H : ℝ,
    ∀ (x : T.Pt T.tripod) (_hx : x ∈ T.cbsSet K ∩ T.ptLE T.tripod d),
      x ∉ (I K d).excCore → H ≤ (I K d).h x →
      Nonempty (SelectedArithmeticWitness.{u, v} (AG := AG) (TG := TG) (I K d) C x)

/-- The unchanged `c2_final` lemma absorbs the quadratic comparison allowance
by using `e' = eStar + C/4` and `δ' = deltaBound d + C`. -/
theorem c2_with_uniform_defect {K : T.CBS} {d : ℕ}
    (I : Corollary22Inputs T K d) (pnt : PrimeCountingBound)
    (hd : 1 ≤ d) {C : ℝ} (hC : 0 ≤ C) {x : T.Pt T.tripod}
    (W : SelectedArithmeticWitness.{u, v} (AG := AG) (TG := TG) I C x)
    (hh : 1 ≤ I.h x) (hε : epsilonE (deltaBound d + C) (I.h x) ≤ 1) :
    1 / 6 * I.h x ≤ (1 + epsilonE (deltaBound d + C) (I.h x)) *
      (T.logDiff T.tripod x + T.logCond T.tripod x) + (40 * pnt.η + I.B / 3) ∧
      0 ≤ T.logDiff T.tripod x + T.logCond T.tripod x := by
  let δ : ℝ := deltaBound d
  let δ' : ℝ := δ + C
  let r : ℝ := Real.sqrt (I.h x)
  let lg : ℝ := Real.log (2 * δ' * I.h x)
  have hδ1 : 1 ≤ δ := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [δ, deltaBound]
    nlinarith
  have hδle : δ ≤ δ' := by dsimp [δ']; linarith
  have hδ'1 : 1 ≤ δ' := hδ1.trans hδle
  have hr0 : 0 < r := by dsimp [r]; exact Real.sqrt_pos.mpr (by linarith)
  have hrr : r * r = I.h x := Real.mul_self_sqrt (by linarith)
  have hℓ7 : (7 : ℝ) ≤ W.X.ℓ := by exact_mod_cast W.cert.seven_le
  have hℓpos : (0 : ℝ) < W.X.ℓ := by linarith
  have hlog0 : 0 ≤ Real.log (2 * δ * I.h x) :=
    Real.log_nonneg (by nlinarith)
  have hlogle : Real.log (2 * δ * I.h x) ≤ lg := by
    dsimp [lg]
    apply Real.log_le_log (by positivity)
    nlinarith
  have hlg1 : 1 ≤ lg := by
    have harg : Real.exp 1 ≤ 2 * δ' * I.h x := by
      have := Real.exp_one_lt_d9
      have hδlarge : 552960 ≤ δ' := by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        dsimp [δ', δ, deltaBound]
        nlinarith
      nlinarith
    dsimp [lg]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) harg
  have hprime_upper : (W.X.ℓ : ℝ) ≤ 10 * δ' * r * lg := by
    calc (W.X.ℓ : ℝ) ≤ 10 * δ * r * Real.log (2 * δ * I.h x) := W.prime_upper
      _ ≤ 10 * δ' * r * lg := by gcongr
  have hlogQ : I.h x ≤ W.X.qPilot.logQ + I.B + 6 * (r * lg) := by
    have hmul := mul_le_mul_of_nonneg_left hlogle hr0.le
    have hbase := W.height_comparison
    change I.h x ≤ W.X.qPilot.logQ + I.B +
      6 * (r * Real.log (2 * δ * I.h x)) at hbase
    linarith
  have hΔ : 0 ≤ C * (W.X.ℓ : ℝ) ^ 2 := mul_nonneg hC (sq_nonneg _)
  have hallow : heightAllowance W.X.ℓ (C * (W.X.ℓ : ℝ) ^ 2) ≤ 5 * C * W.X.ℓ := by
    unfold heightAllowance
    exact quadratic_defect_allowance hℓ7 hΔ le_rfl
  have h110 := W.inv.theorem110_of_arithmeticComparison W.cert pnt hΔ W.comparison
  have h110' : 1 / 6 * W.X.qPilot.logQ ≤
      (1 + 20 * (W.X.dmod : ℝ) / W.X.ℓ) * (W.inv.logDtpd + W.inv.logFtpd) +
      20 * (((W.inv.eStar : ℝ) + C / 4) * W.X.ℓ + pnt.η) := by
    nlinarith [h110, hallow]
  have hdm : 20 * (W.X.dmod : ℝ) ≤ δ' := by
    have hbound : (W.X.dmod : ℝ) ≤ d := by exact_mod_cast W.degree_bound
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    dsimp [δ', δ, deltaBound]
    nlinarith
  have he : (W.inv.eStar : ℝ) + C / 4 ≤ δ' := by
    have h1 : (W.inv.emod : ℝ) ≤ W.X.dmod := by exact_mod_cast W.inv.emod_le_dmod
    have h2 : (W.X.dmod : ℝ) ≤ d := by exact_mod_cast W.degree_bound
    rw [W.inv.eStar_cast]
    dsimp [δ', δ, deltaBound]
    nlinarith
  have hDF0 : 0 ≤ W.inv.logDtpd + W.inv.logFtpd :=
    add_nonneg W.inv.logDtpd_nonneg W.inv.logFtpd_nonneg
  have hLC0 : 0 ≤ T.logDiff T.tripod x + T.logCond T.tripod x := by
    linarith [W.different_match, W.conductor_bound, hDF0]
  refine ⟨?_, hLC0⟩
  exact c2_final hr0 hrr hlg1 hδ'1 W.prime_lower hprime_upper hdm he hDF0
    I.B_nonneg (by linarith [pnt.one_lt_η]) h110' hlogQ W.different_match
    W.conductor_bound (by dsimp [lg, r, δ', δ]; rfl) hε

/-- The uniform selected-witness comparison suffices for Statement II.
The finite exceptional set absorbs all points below the comparison threshold
or the enlarged tolerance threshold. -/
theorem statementII_of_uniformSelectedComparison
    (I : ∀ (K : T.CBS) (d : ℕ), Corollary22Inputs T K d)
    (pnt : PrimeCountingBound)
    (hcomp : UniformSelectedComparison.{u, v} (AG := AG) (TG := TG) I) : T.StatementII := by
  intro d ε hε K
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · rw [hd0, T.ptLE_zero, Set.inter_empty]
    exact DiscrepancyLE.empty
  obtain ⟨C, hC, H₀, hselected⟩ := hcomp K d hd
  let Id := I K d
  let δ' := deltaBound d + C
  have hδ'1 : 1 ≤ δ' := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [δ', deltaBound]
    nlinarith
  let ε₀ : ℝ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  let H : ℝ := max H₀ (max (((60 * δ') ^ 2 * (2 * δ' + 4) / ε₀) ^ 4) 1)
  let S := T.cbsSet K ∩ T.ptLE T.tripod d
  let Exc : Set (T.Pt T.tripod) := (Id.excCore ∩ S) ∪ {x | x ∈ S ∧ Id.h x ≤ H}
  have hExc_fin : Exc.Finite := Id.excCore_finite.union (Id.northcott H)
  have hgood : Id.h ≲[S \ Exc]
      (6 * (1 + ε)) • (T.logDiff T.tripod + T.logCond T.tripod) := by
    refine ⟨6 * (40 * pnt.η + Id.B / 3), fun x hx => ?_⟩
    obtain ⟨hxS, hxE⟩ := hx
    have hxe : x ∉ Id.excCore := fun h => hxE (Or.inl ⟨h, hxS⟩)
    have hxH : H < Id.h x := by
      by_contra hle
      exact hxE (Or.inr ⟨hxS, not_lt.mp hle⟩)
    have hh1 : 1 ≤ Id.h x :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hxH.le
    have hsmall : epsilonE δ' (Id.h x) ≤ ε₀ := by
      apply epsilonE_le hδ'1 hε₀
      · exact (le_trans (le_max_left _ _) (le_max_right _ _)).trans hxH.le
      · exact hh1
    obtain ⟨W⟩ := hselected x hxS hxe ((le_max_left _ _).trans hxH.le)
    obtain ⟨hc2, hnn⟩ := c2_with_uniform_defect Id pnt hd hC W hh1
      (hsmall.trans (min_le_right _ _))
    have hmono : (1 + epsilonE δ' (Id.h x)) *
        (T.logDiff T.tripod x + T.logCond T.tripod x) ≤
        (1 + ε) * (T.logDiff T.tripod x + T.logCond T.tripod x) :=
      mul_le_mul_of_nonneg_right (by linarith [hsmall, min_le_left ε 1]) hnn
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linarith
  have hht : T.htCan T.tripod ≲[S \ Exc] (1 / 6 : ℝ) • Id.h :=
    (Id.htCan_equiv.ge).mono fun x hx => hx.1.1
  have hcomb : T.htCan T.tripod ≲[S \ Exc]
      (1 + ε) • (T.logDiff T.tripod + T.logCond T.tripod) := by
    refine hht.trans ?_
    have := hgood.smul (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [smul_smul, show (1 / 6 : ℝ) * (6 * (1 + ε)) = 1 + ε by ring] at this
    exact this
  have hsub : S ⊆ (S \ Exc) ∪ Exc := fun x hx => by
    by_cases h : x ∈ Exc
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  exact (hcomb.union (DiscrepancyLE.of_finite hExc_fin)).mono hsub

/-- A full conditional reduction to classical ABC for the tripod. The inputs
`I` can be the existing canonical Legendre height inputs. The only new
comparison requirement is the explicit uniform selected-witness proposition. -/
theorem classicalABC_of_uniformSelectedComparison
    (I : ∀ (K : Tripod.tripodTheory.CBS) (d : ℕ),
      Corollary22Inputs Tripod.tripodTheory K d)
    (pnt : PrimeCountingBound)
    (hcomp : UniformSelectedComparison.{u, v} (T := Tripod.tripodTheory)
      (AG := AG) (TG := TG) I) : ClassicalABC :=
  Tripod.classicalABC_of_statementI
    (Tripod.statementI_of_statementII (statementII_of_uniformSelectedComparison I pnt hcomp))

open Tripod Anabelian LocalConstruct

/-- The existing, constructed height inputs for the canonical Legendre curves.
No new height-theoretic or prime-counting hypotheses are added here. -/
noncomputable def legendreInputs (Pi1 : EtalePi1Theory.{0})
    (K : CompactlyBounded) (d : ℕ) : Corollary22Inputs tripodTheory K d :=
  (curveInputs tripodProviders K d
    (show CurveFactsProp tripodProviders K d (cyclicConst K) from ⟨cyclicBoundOdd _ K d⟩)
    (coreFiniteness Pi1 _ K d) northcottHyp
    torsionDegreeBound_three' torsionDegreeBound_five'
    (legendreHeight _ K) (twoAdicBound _ K) (logCondGe _) (logCondLe _)).toCorollary22Inputs

/-- Classical ABC from the uniform comparison on point-indexed witnesses,
using the existing constructed Legendre inputs and explicit prime bound. -/
theorem classicalABC_of_uniformSelectedComparison_legendre
    (Pi1 : EtalePi1Theory.{0}) (Tp : TemperedPi1Theory Pi1)
    (hcomp : UniformSelectedComparison.{0, 0} (T := tripodTheory)
      (AG := modelAG Pi1) (TG := modelTG Pi1 Tp)
      (legendreInputs Pi1)) : ClassicalABC :=
  classicalABC_of_uniformSelectedComparison (legendreInputs Pi1)
    primeCountingBoundExplicit hcomp

/-- The genuine theory still requires the existing [CanLift] Proposition 2.7
input. The comparison proposition is explicit and remains unproved. -/
theorem classicalABC_of_uniformSelectedComparison_genuine (h27 : AffOrbicurve.CanLift27.{0})
    (hcomp : UniformSelectedComparison.{0, 0} (T := tripodTheory)
      (AG := modelAG (genuinePi1Theory h27))
      (TG := modelTG (genuinePi1Theory h27) (temperedTheory (genuineEtaleData h27)))
      (legendreInputs (genuinePi1Theory h27))) : ClassicalABC :=
  classicalABC_of_uniformSelectedComparison_legendre (genuinePi1Theory h27)
    (temperedTheory (genuineEtaleData h27)) hcomp

end Iut.DefectRoute
