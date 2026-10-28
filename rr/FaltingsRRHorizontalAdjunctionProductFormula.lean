import FaltingsRRHorizontalAdjunctionFiniteLog
import FaltingsRRActualHorizontalFullInsertion
import FaltingsRRActualCanonicalPresentationGlobal
import FaltingsRRActualCanonicalResidueDeterminant

/-! PRIVATE INCOMPLETE SOURCE CONSUMER, UNCOMPILED.
The final import/metric endpoint is explicitly pending its actual residue
matrix proof. No such identity is assumed as a parameter or declared here.
Once that genuine producer exists, the body below is the literal product
formula on its SAME canonical frames and independently defined b_E. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.Calculus
open scoped Classical BigOperators nonZeroDivisors
local macro "adjLogLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "adjLogOrdered%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedPoints_nodup)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (omega_rel : (adjLogLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve))
  (eOmega : (adjLogLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
  (hcanonical : actualRRCanonicalDivisorPresentation C hregular hdim hSmooth
    P A hConnected omega_rel eOmega)
  (p : (adjLogLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (adjLogLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (adjLogLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "hO" => locallyRankOne_unit C.X
local notation "DB" => (originalSupportedUnitDetData C₀ E).lattice
local notation "DW" => originalAdjunctionDualQuotientDet C E
local notation "c" => originalAdjunctionCanonicalScalar C E hO
local notation "QB" w:arg => actualRRRestrictionUnitFrameNorm C₀ E w.embedding
local notation "QW" w:arg => actualRRHorizontalCanonicalResidueFrameNorm C hregular hdim hSmooth
  w (P w) (A w) (hConnected w) p hp omega_rel eOmega
local notation "V" w:arg => actualRRUnitOrderedGreenFactor C₀ w.embedding hSmooth
  (P w) (A w) (hConnected w) (primeHorizontalOrderedPoints C₀ E w.embedding)

/-- Same canonical numerator/unit restriction line for the actual Serre
ideal target. Its frame metric is the genuine word tensor metric transported
through the original Serre-word equivalence, not a metric supplied here. -/
def actualRRCanonicalResidueRestrictionLine : MetrizedFractionalLine K where
  lattice := (ActualRR.fractionalCoordinates (DW * DB⁻¹) : FractionalIdeal (𝓞 K)⁰ K)
  lattice_ne_zero := Units.ne_zero _
  logScale w := Real.log (QW w) - Real.log (QB w)

include hcanonical in
/-- Product formula closes the canonical constant relation on the ACTUAL SI
restriction line. Its only geometric input is the named actual producer
from the pending import, never an added premise of this declaration. -/
theorem actualRRHorizontalConstant_canonical_restriction :
    2 * actualRRHorizontalConstant C₀ hregular hdim hSmooth P A hConnected p hp +
      (actualRRCanonicalResidueRestrictionLine C hregular hdim hSmooth P A hConnected
        omega_rel eOmega p hp).arakelovDegree = 0 := by
  let NB : ℝ := FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DB : FractionalIdeal (𝓞 K)⁰ K)
  let NW : ℝ := FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DW : FractionalIdeal (𝓞 K)⁰ K)
  have hNB : NB ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (ActualRR.fractionalCoordinates DB)))
  have hNW : NW ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (ActualRR.fractionalCoordinates DW)))
  have hc (w : InfinitePlace K) : ‖w.embedding c‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).mpr (originalAdjunctionCanonicalScalar_ne_zero C E hO))
  have hV (w : InfinitePlace K) : V w ≠ 0 := ne_of_gt
    (actualRRUnitOrderedGreenFactor_pos C₀ w.embedding hSmooth (P w) (A w) (hConnected w)
      (primeHorizontalOrderedPoints C₀ E w.embedding) ((adjLogOrdered%) C₀ E w.embedding))
  have hQB (w : InfinitePlace K) : QB w ≠ 0 := ne_of_gt (actualRRRestrictionUnitFrameNorm_pos C₀ E w.embedding)
  have hmetric (w : InfinitePlace K) : ‖w.embedding c‖ * (V w)⁻¹ ^ 2 = QW w * QB w :=
    actualRRAdjunctionCanonicalScalar_metric C hregular hdim hSmooth P A hConnected
      omega_rel eOmega hcanonical w p hp
  have hQW (w : InfinitePlace K) : QW w ≠ 0 := by
    have hprod : QW w * QB w ≠ 0 := by
      rw [← hmetric]
      exact mul_ne_zero (hc w) (pow_ne_zero _ (inv_ne_zero (hV w)))
    exact (mul_ne_zero_iff.mp hprod).1
  have harch (w : InfinitePlace K) :
      Real.log ‖w.embedding c‖ - 2 * Real.log (V w) =
        Real.log (QW w) + Real.log (QB w) := by
    have h := congrArg Real.log (hmetric w)
    rw [Real.log_mul (hc w) (pow_ne_zero _ (inv_ne_zero (hV w))),
      Real.log_mul (hQW w) (hQB w), Real.log_pow, Real.log_inv] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h]
  have hsum := Finset.sum_congr (s := Finset.univ) (t := Finset.univ) rfl
    (fun w _ => congrArg (fun x : ℝ => (w.mult : ℝ) * x) (harch w))
  have hfinite := originalAdjunctionCanonicalScalar_logNormProduct C E hO
  have hNorm : (FractionalIdeal.absNorm
      (ActualRR.fractionalCoordinates (DW * DB⁻¹) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) = NW / NB := by
    simp only [ActualRR.fractionalCoordinates, map_mul, map_inv, Units.val_mul,
      map_units_inv, Rat.cast_mul, Rat.cast_inv, div_eq_mul_inv, NB, NW]
  change 2 * (-Real.log NB - (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (QB w)) -
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (V w)) +
    (-Real.log (FractionalIdeal.absNorm
      (ActualRR.fractionalCoordinates (DW * DB⁻¹) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) -
      ∑ w : InfinitePlace K, (w.mult : ℝ) * (Real.log (QW w) - Real.log (QB w))) = 0
  rw [hNorm, Real.log_div hNW hNB]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_left_comm _ (2 : ℝ), ← Finset.mul_sum] at hsum ⊢
  change Real.log NB + Real.log NW = _ at hfinite
  linarith only [hfinite, hsum]
end ArithCoh.Faltings.RiemannRochConstruction
