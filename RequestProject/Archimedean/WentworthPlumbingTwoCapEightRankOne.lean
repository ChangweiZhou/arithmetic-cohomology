module

public import RequestProject.Archimedean.WentworthPlumbingTwoCapClosedDtN
public import RequestProject.Archimedean.WentworthPlumbingHaarRankOneConjugation
public import RequestProject.Archimedean.WentworthActualGeometricDtNNuclearWitness
public import RequestProject.Archimedean.WentworthActualAnnulusRankOneNuclearMass
public import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false

/-!
# TWO original compact exteriors: explicit eight-family rank-one sewing

The exact true two-cap sewn bounded correction is
  Q_plus + S_t Q_minus S_t.
Each ORIGINAL compact exterior Q is already identified with
FOUR signed rank-one Hilbert series:
  + annulus(+m), + annulus(-m),
  - geometry-transfer(+m), - geometry-transfer(-m).
The original sewing map S_t is a CONCRETE Haar isometry, and
the preceding source proves
  S_t rankOne(u,v) S_t = rankOne(S_t u, S_t† v).

Therefore the sewn two-cap correction has EIGHT individual
rank-one series, and the norm of each transported summand is
bounded by its pre-sewing original operator norm. The source
below proves the full two-cap operator equality using the
previous continuous-operator sum interchange; nothing is
assumed about diagonalization of either original harmonic
continuation.

This is an ELEMENTARY nuclear presentation of the physical
two-cap boundary correction, not a constructed Schatten-1
ideal element and not a Fredholm/zeta determinant. Identification
with the GLOBAL plumbed-surface Neumann jump and its metric
remains independently open.

SOURCE ONLY, no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

open ArithCoh.Archimedean
open ArithCoh.Archimedean.WentworthCircle
open ArithCoh.Archimedean.WentworthForward

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
local notation "HC" => WentworthCircle.H

/-- Two independent ORIGINAL signed rank-one annulus pieces of
a specific actual compact exterior cap, not an abstract
rank-two Fourier perturbation. -/
noncomputable def OriginalCompactExteriorCap.annulusPair
    {a : ℝ} (cap : OriginalCompactExteriorCap σ a)
    (n : ℕ) : HC →L[ℂ] HC :=
  signedHaarAnnulusRankOnePlus (Real.exp (a-cap.b)) n +
    signedHaarAnnulusRankOneMinus (Real.exp (a-cap.b)) n

/-- The same cap's two ORIGINAL signed rank-one GEOMETRIC
harmonic-continuation transfer pieces, with its own true
chart, area density and compact exterior. -/
noncomputable def OriginalCompactExteriorCap.transferPair
    {a : ℝ} (cap : OriginalCompactExteriorCap σ a)
    (n : ℕ) : HC →L[ℂ] HC := by
  letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
    complexRationalPointTopology cap.C σ
  exact
    complexFibreGeometricSignedHaarRankOnePlus
      cap.C σ cap.hSmooth cap.P cap.A cap.j
        a cap.b cap.hab.le cap.hB (Real.exp (a-cap.b)) n +
    complexFibreGeometricSignedHaarRankOneMinus
      cap.C σ cap.hSmooth cap.P cap.A cap.j
        a cap.b cap.hab.le cap.hB (Real.exp (a-cap.b)) n

/-- The actual ORIGINAL cap Q is identified with these exact
four signed rank-one families, two for the annular diagonal,
two for the non-Fourier-diagonal outer geometric continuation. -/
theorem OriginalCompactExteriorCap.Q_eq_rankOne_series
    {a : ℝ} (cap : OriginalCompactExteriorCap σ a) :
    cap.Q =
      (∑' n : ℕ, cap.annulusPair n) -
      (∑' n : ℕ, cap.transferPair n) := by
  letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
    complexRationalPointTopology cap.C σ
  exact complexFibreActualExteriorBoundedFourierDefectComplex_eq_four_rankOne_families
    cap.C σ cap.hSmooth cap.P cap.A cap.j
      a cap.b cap.hab cap.hA cap.hB

/-- The ORIGINAL actual annulus pair series is norm-summable;
the proof retains the norms of BOTH separate signed rank-one
projections, rather than estimating their sum by fiat. -/
theorem OriginalCompactExteriorCap.annulusPair_summable
    {a : ℝ} (cap : OriginalCompactExteriorCap σ a) :
    Summable cap.annulusPair := by
  let eps : ℝ := Real.exp (a-cap.b)
  have heps0 : 0 ≤ eps := (Real.exp_pos _).le
  have heps1 : eps < 1 :=
    Real.exp_lt_one_iff.mpr (sub_neg.mpr cap.hab)
  have hMass : Summable (fun n : ℕ =>
    ‖signedHaarAnnulusRankOnePlus eps n‖ +
    ‖signedHaarAnnulusRankOneMinus eps n‖) :=
    signedHaarAnnulusRankOne_pair_mass_summable eps heps0 heps1
  apply Summable.of_norm_bounded hMass
  intro n
  exact norm_add_le _ _

/-- The ORIGINAL cap's GEOMETRIC signed continuation pair is
norm-summable from its explicit two-operator rank-one mass
estimate, without any unjustified commutation of E_R^{-1}
with the Fourier basis. -/
theorem OriginalCompactExteriorCap.transferPair_summable
    {a : ℝ} (cap : OriginalCompactExteriorCap σ a) :
    Summable cap.transferPair := by
  letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
    complexRationalPointTopology cap.C σ
  let eps : ℝ := Real.exp (a-cap.b)
  have heps0 : 0 ≤ eps := (Real.exp_pos _).le
  have heps1 : eps < 1 :=
    Real.exp_lt_one_iff.mpr (sub_neg.mpr cap.hab)
  have hMass :=
    complexFibreGeometricSignedHaarRankOne_mass_summable
      cap.C σ cap.hSmooth cap.P cap.A cap.j
      a cap.b cap.hab.le cap.hB eps heps0 heps1
  apply Summable.of_norm_bounded hMass
  intro n
  exact norm_add_le _ _

/-- Transport the SECOND original cap's entire rank-one
operator series through the ACTUAL physical angular sewing
isometry, preserving norm convergence term by term. -/
theorem OriginalCompactExteriorCap.sewn_annulus_tsum
    {a : ℝ} (cap : OriginalCompactExteriorCap σ a)
    (phi : Angle) :
    sewingSandwich phi (∑' n : ℕ, cap.annulusPair n) =
      ∑' n : ℕ, sewingSandwich phi (cap.annulusPair n) :=
  sewingSandwich_tsum phi cap.annulusPair
    (cap.annulusPair_summable)

/-- The corresponding original GEOMETRIC exterior harmonic
continuation transfer series survives the actual angular
sewing without any Fourier-diagonal hypothesis. -/
theorem OriginalCompactExteriorCap.sewn_transfer_tsum
    {a : ℝ} (cap : OriginalCompactExteriorCap σ a)
    (phi : Angle) :
    sewingSandwich phi (∑' n : ℕ, cap.transferPair n) =
      ∑' n : ℕ, sewingSandwich phi (cap.transferPair n) :=
  sewingSandwich_tsum phi cap.transferPair
    (cap.transferPair_summable)

/-- MAIN TWO-CAP NUCLEAR SOURCE RESULT:
The correction built from TWO INDEPENDENT ORIGINAL compact
surface exterior DtN maps and their ACTUAL balanced-seam
angular identification has an exact eight-signed-rank-one
norm-convergent operator decomposition.

Each series term has algebraic rank <=2 only because it is
written as a pair: its two constituent signed pieces are
literal rank ONE and remain so under sewing, as proved in
WentworthPlumbingHaarRankOneConjugation.

The plus and minus compact-fibre harmonic continuation
operators remain non-diagonal and independent. -/
theorem twoCapSewnQ_eq_eight_rankOne_series
    {a : ℝ}
    (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) :
    twoCapSewnQ σ plus minus t =
      ((∑' n : ℕ, plus.annulusPair n) -
       (∑' n : ℕ, plus.transferPair n)) +
      ((∑' n : ℕ,
        sewingSandwich (t.arg : Angle) (minus.annulusPair n)) -
       (∑' n : ℕ,
        sewingSandwich (t.arg : Angle) (minus.transferPair n))) := by
  let phi : Angle := (t.arg : Angle)
  have hPlus := plus.Q_eq_rankOne_series
  have hMinus := minus.Q_eq_rankOne_series
  change plus.Q + sewingSandwich phi minus.Q = _
  rw [hPlus, hMinus]
  have hSub :
      sewingSandwich phi
        ((∑' n : ℕ, minus.annulusPair n) -
         (∑' n : ℕ, minus.transferPair n)) =
      sewingSandwich phi (∑' n : ℕ, minus.annulusPair n) -
      sewingSandwich phi (∑' n : ℕ, minus.transferPair n) :=
    (sewingSandwichCLM phi).map_sub _ _
  rw [hSub, minus.sewn_annulus_tsum phi,
      minus.sewn_transfer_tsum phi]

/-- All EIGHT original one-dimensional Hilbert summands have
a concrete SEWN version. Each transported rank-one piece
still has the exact original-source rank ONE, not just a
trace-class bound for an unnamed compact operator. -/
theorem twoCapSewnQ_minusRankOne_source
    (phi : Angle) (u v : HC) :
    sewingSandwich phi (InnerProductSpace.rankOne ℂ u v) =
      InnerProductSpace.rankOne ℂ
        (sewingHaarCLM phi u)
        ((sewingHaarCLM phi).adjoint v) :=
  sewingSandwich_rankOne phi u v

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
