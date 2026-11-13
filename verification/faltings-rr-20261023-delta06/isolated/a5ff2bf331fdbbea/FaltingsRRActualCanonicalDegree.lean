import FaltingsRRActualNumericalInfinity
import FaltingsRRActualIntersection
import RequestProject.SerreLambda.S3BSerreTwoTermComparison
import RequestProject.SerreLambda.IntegralDualDeterminant
import RequestProject.Faltings.Calculus.ArakelovFiniteKernelInfinityGluing
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!


The norm below is the actual finite signed pointUp/pointDown fold from ONE
unit determinant norm at each infinite place, with the native Euler metric
action. No norm on a nonzero finite divisor is an input. Its sole upstream
mathematical obligation is the explicitly named original arithmetic
 twistDown / ordered-point determinant bridge in FaltingsRRActualFiniteSignedNorm.

The Haar chi is literally originalPointNormHaarChi, retaining both torsion
terms and the base covolume. The complete numerical infinite increment is
proved for this same family. The canonical-degree application uses the
existing S3B quasi-isomorphism and actual generic dual base-change, not an
assumed degree or a normalized trace scalar. The final quadratic pairing
application uses the literal actualRRIntersection constructor; no arbitrary
finite intersection pairing, kernel, or diagonal is accepted as a premise.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.SerreLambda ArithCoh.Geom ArithCoh.SheafCoh
open scoped Classical TensorProduct BigOperators

local macro "wholeInfinityLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "wholeInfinityEuler%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsActualNativeSignedEuler
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "wholeInfinityHaar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction


section CanonicalDegreeApplication
/- These are private rank applications to the existing finite S3B model.
No alternative duality, curve Riemann--Roch, or h0 assumption is introduced. -/
private theorem actualInfinity_tensor_finrank
    {R K : Type} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
    (M : Type) [AddCommGroup M] [Module R M] :
    Module.finrank K (K ⊗[R] M) = Module.finrank R M :=
  (TensorProduct.isBaseChange R M K).finrank_eq

private theorem actualInfinity_twoTermEuler
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {P0 P1 : Type} [AddCommGroup P0] [Module R P0]
    [AddCommGroup P1] [Module R P1]
    [Module.Finite R P0] [Module.Finite R P1] (d : P0 →ₗ[R] P1) :
    (Module.finrank R (ArithCoh.TwoTermH0 d) : ℝ) -
      Module.finrank R (ArithCoh.TwoTermH1 d) =
        (Module.finrank R P0 : ℝ) - Module.finrank R P1 := by
  have hk := (LinearMap.ker d).finrank_quotient_add_finrank
  rw [d.quotKerEquivRange.finrank_eq] at hk
  have hc := (LinearMap.range d).finrank_quotient_add_finrank
  have hk' : (Module.finrank R (LinearMap.range d) : ℝ) +
      Module.finrank R (LinearMap.ker d) = Module.finrank R P0 := by
    exact_mod_cast hk
  have hc' : (Module.finrank R (P1 ⧸ LinearMap.range d) : ℝ) +
      Module.finrank R (LinearMap.range d) = Module.finrank R P1 := by
    exact_mod_cast hc
  change (Module.finrank R (LinearMap.ker d) : ℝ) -
    Module.finrank R (P1 ⧸ LinearMap.range d) = _
  linarith only [hk', hc']

/-- Apply the already proved actual projective-dual generic-fibre equivalence.
No freeness over the ring of integers, nor a replacement dual, is assumed. -/
private theorem actualInfinity_projectiveDualRank
    {R K : Type} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (M : Type) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    Module.finrank R (Module.Dual R M) = Module.finrank R M := by
  rw [← actualInfinity_tensor_finrank (K := K) (Module.Dual R M),
    (integralDualBaseChange (R := R) (K := K) M).finrank_eq,
    Subspace.dual_finrank_eq, actualInfinity_tensor_finrank (K := K) M]

variable {K : Type} [Field K] [NumberField K]

/-- Existing S3B on the actual arithmetic target, read only at Euler rank.
The original full kernel/cokernel isomorphisms include torsion; taking generic
rank discards no free contribution. Trace normalization plays no role here. -/
private theorem actualInfinity_arithmeticS3BEuler
    (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L) :
    ((originalHRRank C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL) 0 : ℝ) -
      originalHRRank C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL) 1) =
      -((originalHRRank C.toProjectiveFlatRelativeCurve L 0 : ℝ) -
        originalHRRank C.toProjectiveFlatRelativeCurve L 1) := by
  let C0 := C.toProjectiveFlatRelativeCurve
  let M := commonCechFiniteModel C0 L hL
  let N := arithmeticSerreTargetFiniteModel C L hL
  let u := arithmeticS3BSerreTwoTermComparison C L hL
  have hu := arithmeticS3BSerreTwoTermComparison_isQuasiIso C L hL
  let eN0 := (N.H0_equiv.trans
    (commonCechTruncationH0 C0 (arithmeticSerreTarget C L hL))).symm.trans
      (LinearEquiv.ofBijective u.H0map hu.1)
  let eN1 := (N.H1_equiv.trans
    (commonCechTruncationH1 C0 (arithmeticSerreTarget C L hL)
      (arithmeticSerreTarget_locallyRankOne C L hL))).symm.trans
      (LinearEquiv.ofBijective u.H1map hu.2)
  let eM0 := M.H0_equiv.trans (commonCechTruncationH0 C0 L)
  let eM1 := M.H1_equiv.trans (commonCechTruncationH1 C0 L hL)
  have hN0 := eN0.finrank_eq
  have hN1 := eN1.finrank_eq
  have hM0 := eM0.finrank_eq
  have hM1 := eM1.finrank_eq
  have hdual := actualInfinity_twoTermEuler (ArithCoh.DRR.dualD M.d)
  have hmodel := actualInfinity_twoTermEuler M.d
  have hP0 := actualInfinity_projectiveDualRank (R := 𝓞 K) (K := K) M.P0
  have hP1 := actualInfinity_projectiveDualRank (R := 𝓞 K) (K := K) M.P1
  change (Module.finrank K (K ⊗[𝓞 K] HR (baseHom C0.f)
      (arithmeticSerreTarget C L hL) 0) : ℝ) -
      Module.finrank K (K ⊗[𝓞 K] HR (baseHom C0.f)
        (arithmeticSerreTarget C L hL) 1) =
    -((Module.finrank K (K ⊗[𝓞 K] HR (baseHom C0.f) L 0) : ℝ) -
      Module.finrank K (K ⊗[𝓞 K] HR (baseHom C0.f) L 1))
  simp only [actualInfinity_tensor_finrank]
  rw [hN0, hN1, ← hM0, ← hM1, hdual, hmodel, hP1, hP0]
  ring

private theorem actualInfinity_unitLocallyRankOne
    (C : ProjectiveFlatRelativeCurve K) :
    LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf) :=
  fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso (⊤ : C.X.Opens).ι⟩⟩

/-- Literal evaluation of the unit inverse identifies the S3B unit target
with the already fixed relative adjunction line, not a new canonical line. -/
private def actualInfinity_serreUnitIso (C : LCIProjectiveFlatRelativeCurve K) :
    arithmeticSerreTarget C (SheafOfModules.unit C.X.ringCatSheaf)
      (actualInfinity_unitLocallyRankOne C.toProjectiveFlatRelativeCurve) ≅ omegaAdj C := by
  let U := SheafOfModules.unit C.X.ringCatSheaf
  let hU := actualInfinity_unitLocallyRankOne C.toProjectiveFlatRelativeCurve
  let e : lineInverse U hU ≅ U :=
    (sheafTensorLeftUnitIso (lineInverse U hU)).symm ≪≫ lineInverseEvaluation U hU
  exact sheafTensorIso (Iso.refl (omegaAdj C)) e ≪≫ sheafTensorRightUnitIso (omegaAdj C)

/-- Canonical degree of the SAME signed divisor representing omegaAdj.
Its only representation datum is an actual sheaf isomorphism. The numerical
value is derived from native signed Euler, existing S3B, and the proved unit
constant/genus calculation. No degree, h0, or genus numeral is a premise. -/
theorem actualRRCanonicalDegree_from_existingS3B
    (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (omega_rel : (wholeInfinityLines% actualRRDivisor) C.toProjectiveFlatRelativeCurve)
    (eOmega : (wholeInfinityLines% actualRRDivisorSheaf)
        C.toProjectiveFlatRelativeCurve hregular hdim omega_rel ≅ omegaAdj C) :
    (∑ p ∈ omega_rel.1.support, (omega_rel.1 p : ℝ) *
        (wholeInfinityEuler% actualRRPrimeGenericDegree)
          C.toProjectiveFlatRelativeCurve hregular hdim p) =
      2 * (Module.finrank K (HR (baseHom (genericFibreMap C.toProjectiveFlatRelativeCurve))
        (SheafOfModules.unit (genericFibre C.toProjectiveFlatRelativeCurve).ringCatSheaf) 1) : ℝ) - 2 := by
  let C0 := C.toProjectiveFlatRelativeCurve
  have hdiv := actualOriginalDivisorEulerRank_finiteDegree
    C0 hregular hdim σ hSmooth hGI omega_rel
  have hunit := originalNativeUnitEulerRank C0 σ hSmooth hGI
  have hserre := actualInfinity_arithmeticS3BEuler C
    (SheafOfModules.unit C.X.ringCatSheaf) (actualInfinity_unitLocallyRankOne C0)
  have hO := (wholeInfinityEuler% actualRRNativeEuler_iso) C0 eOmega
  have hT := (wholeInfinityEuler% actualRRNativeEuler_iso) C0
    (actualInfinity_serreUnitIso C)
  change ((originalHRRank C0 ((wholeInfinityLines% actualRRDivisorSheaf)
      C0 hregular hdim omega_rel) 0 : ℝ) -
    originalHRRank C0 ((wholeInfinityLines% actualRRDivisorSheaf)
      C0 hregular hdim omega_rel) 1) =
      ((originalHRRank C0 (omegaAdj C) 0 : ℝ) - originalHRRank C0 (omegaAdj C) 1) at hO
  change ((originalHRRank C0 (arithmeticSerreTarget C
      (SheafOfModules.unit C.X.ringCatSheaf) (actualInfinity_unitLocallyRankOne C0)) 0 : ℝ) -
    originalHRRank C0 (arithmeticSerreTarget C
      (SheafOfModules.unit C.X.ringCatSheaf) (actualInfinity_unitLocallyRankOne C0)) 1) =
      ((originalHRRank C0 (omegaAdj C) 0 : ℝ) - originalHRRank C0 (omegaAdj C) 1) at hT
  linarith only [hdiv, hunit, hserre, hO, hT]

end CanonicalDegreeApplication


#print axioms actualRRCanonicalDegree_from_existingS3B
end ArithCoh.Faltings.RiemannRochConstruction
