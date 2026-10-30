import FaltingsRRHorizontalUnitConstant
import FaltingsRRHorizontalResidueFrameNorm

/-! N6 of FRR_ARCH_HALF_PLAN (Phase A1): the product formula of
`FaltingsRRHorizontalAdjunctionProductFormula`, with the pairing scalar c replaced
by the TRACE scalar c′ = `frrTraceScalar C E` (Codex's native trace determinant in
our DB basis, at the fixed residue chart). Its two inputs are now produced:

* hfinite := `originalSupportedResidueTraceScalar_logNormProduct` (finite half (F));
* hmetric := `actualRRHorizontalResidue_metric` (N5, Archimedean half (A)).

No `omega_rel`, `eOmega`, `hcanonical` and no import of
`FaltingsRRActualCanonicalResidueDeterminant`. The restriction line uses
QW := `frrResidueFrameNorm` (Codex native residue point core). -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus
open scoped BigOperators nonZeroDivisors
local macro "adjTraceLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "adjTraceOrdered%" : term =>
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
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K,
    PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (p : (adjTraceLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (adjTraceLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (adjTraceLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "DB" => (originalSupportedUnitDetData C₀ E).lattice
local notation "DW" => originalAdjunctionDualQuotientDet C E
local notation "c" => frrTraceScalar C E
local notation "QB" w:arg => actualRRRestrictionUnitFrameNorm C₀ E (InfinitePlace.embedding w)
local notation "QW" w:arg => frrResidueFrameNorm C E (InfinitePlace.embedding w) hSmooth (P w)
  (A w) (hConnected w)
local notation "V" w:arg => actualRRUnitOrderedGreenFactor C₀ (InfinitePlace.embedding w) hSmooth
  (P w) (A w) (hConnected w) (primeHorizontalOrderedPoints C₀ E (InfinitePlace.embedding w))

/-- The trace-scalar restriction line of the actual Serre ideal target:
lattice DW · DB⁻¹ and log-scale log QW − log QB. -/
def actualRRTraceResidueRestrictionLine : MetrizedFractionalLine K where
  lattice := (ActualRR.fractionalCoordinates (DW * DB⁻¹) : FractionalIdeal (𝓞 K)⁰ K)
  lattice_ne_zero := Units.ne_zero _
  logScale w := Real.log (QW w) - Real.log (QB w)

/-- **Product formula with the trace scalar c′.** Same linear arithmetic as
`actualRRHorizontalConstant_canonical_restriction`, with hfinite and hmetric both
produced (no canonical-presentation input). -/
theorem actualRRHorizontalConstant_trace_restriction :
    2 * actualRRHorizontalConstant C₀ hregular hdim hSmooth P A hConnected p hp +
      (actualRRTraceResidueRestrictionLine C hregular hdim hSmooth P A hConnected
        p hp).arakelovDegree = 0 := by
  let NB : ℝ := FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DB : FractionalIdeal (𝓞 K)⁰ K)
  let NW : ℝ := FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DW : FractionalIdeal (𝓞 K)⁰ K)
  have hNB : NB ≠ 0 := Rat.cast_ne_zero.mpr (FractionalIdeal.absNorm_eq_zero_iff.not.mpr
      (Units.ne_zero (ActualRR.fractionalCoordinates DB)))
  have hNW : NW ≠ 0 := Rat.cast_ne_zero.mpr (FractionalIdeal.absNorm_eq_zero_iff.not.mpr
      (Units.ne_zero (ActualRR.fractionalCoordinates DW)))
  have hc (w : InfinitePlace K) : ‖w.embedding c‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).mpr (frrTraceScalar_ne_zero C E))
  have hV (w : InfinitePlace K) : V w ≠ 0 := ne_of_gt
    (actualRRUnitOrderedGreenFactor_pos C₀ w.embedding hSmooth (P w) (A w) (hConnected w)
      (primeHorizontalOrderedPoints C₀ E w.embedding) ((adjTraceOrdered%) C₀ E w.embedding))
  have hQB (w : InfinitePlace K) : QB w ≠ 0 :=
    ne_of_gt (actualRRRestrictionUnitFrameNorm_pos C₀ E w.embedding)
  have hmetric (w : InfinitePlace K) : ‖w.embedding c‖ * (V w)⁻¹ ^ 2 = QW w * QB w :=
    actualRRHorizontalResidue_metric C E w.embedding hSmooth (P w) (A w) (hConnected w)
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
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun w _ => congrArg (fun x : ℝ => (w.mult : ℝ) * x) (harch w))
  have hfinite := originalSupportedResidueTraceScalar_logNormProduct C E
    (frrResidueChart C E).k (frrResidueChart C E).V (frrResidueChart C E).hV
    (frrResidueChart C E).hj (frrResidueChart C E).ha
  rw [← frrTraceScalar_eq C E] at hfinite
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

#print axioms actualRRHorizontalResidue_metric
#print axioms actualRRHorizontalConstant_trace_restriction
end ArithCoh.Faltings.RiemannRochConstruction
