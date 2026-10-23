import FaltingsRRActualCanonicalDegree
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


section ActualQuadraticInfinity
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "Prime" => (wholeInfinityLines% actualRRPrime) C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C.toProjectiveFlatRelativeCurve w.embedding (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)

include P A hConnected ν0 hν0Hom hν0Pos

/-- The actual hInfinite equation for the terminal RR argument: the same
seed-derived Green norm family, the original Haar chi, the original actual
intersection constructor, and the same signed divisor representing omegaAdj.
Neither finiteI nor its kernel, nor the canonical degree, is a premise. -/
theorem actualRRGreenHaarChi_infinite_quadratic_increment
    (σ : K →+* ℂ) (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (omega_rel : (wholeInfinityLines% actualRRDivisor) C.toProjectiveFlatRelativeCurve)
    (eOmega : (wholeInfinityLines% actualRRDivisorSheaf)
      C.toProjectiveFlatRelativeCurve hregular hdim omega_rel ≅ omegaAdj C)
    (D : (wholeInfinityLines% actualRRDivisor) C.toProjectiveFlatRelativeCurve) (v : InfinitePlace K) (t : ℝ) :
    actualRRGreenHaarChi C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
        (D + infiniteFibre Prime (InfinitePlace K) v t) =
      actualRRGreenHaarChi C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D +
        (actualRRIntersection C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P A hConnected).pair
          (infiniteFibre Prime (InfinitePlace K) v t)
          (2 • D + infiniteFibre Prime (InfinitePlace K) v t - omega_rel) / 2 := by
  let I := actualRRIntersection C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P A hConnected
  let degree := finiteGenericDegreeHom
    ((wholeInfinityEuler% actualRRPrimeGenericDegree) C.toProjectiveFlatRelativeCurve hregular hdim)
  let F := infiniteFibre Prime (InfinitePlace K) v t
  let g : ℝ := Module.finrank K (HR (baseHom (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (SheafOfModules.unit (genericFibre C.toProjectiveFlatRelativeCurve).ringCatSheaf) 1)
  have hcanonical : degree omega_rel.1 = 2 * g - 2 :=
    actualRRCanonicalDegree_from_existingS3B C hregular hdim σ hSmooth hGI omega_rel eOmega
  have hmass : archFibreMass (fun w : InfinitePlace K => if w = v then t else 0) =
      (v.mult : ℝ) * t := by
    simp only [archFibreMass, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have hdegree : degree (2 • D + F - omega_rel).1 =
      2 * degree D.1 - degree omega_rel.1 := by
    change degree (2 • D.1 + 0 - omega_rel.1) = _
    rw [add_zero, map_sub, map_nsmul]
    norm_num
  have hfibre : I.pair (2 • D + F - omega_rel) F =
      degree (2 • D + F - omega_rel).1 *
        archFibreMass (fun w : InfinitePlace K => if w = v then t else 0) := by
    -- The inferred finite pairing is the literal actual prime kernel and
    -- its written symmetry proof inside actualRRIntersection, not a premise.
    exact arakelovInfinityExtension_pair_fibre _ _ _ _
  have hpair : I.pair F (2 • D + F - omega_rel) / 2 =
      (v.mult : ℝ) * t * (degree D.1 + 1 - g) := by
    calc
      _ = I.pair (2 • D + F - omega_rel) F / 2 :=
        congrArg (fun x : ℝ => x / 2) (I.symm F (2 • D + F - omega_rel))
      _ = (degree (2 • D + F - omega_rel).1 *
          archFibreMass (fun w : InfinitePlace K => if w = v then t else 0)) / 2 :=
        congrArg (fun x : ℝ => x / 2) hfibre
      _ = _ := by
        rw [hdegree, hmass, hcanonical]
        ring
  have hchi := actualRRGreenHaarChi_infinite_increment C.toProjectiveFlatRelativeCurve hregular hdim hSmooth
    P A hConnected ν0 hν0Hom hν0Pos σ hGI D v t
  rw [hchi]
  exact congrArg
    (fun x : ℝ => actualRRGreenHaarChi C.toProjectiveFlatRelativeCurve hregular hdim hSmooth
      P A hConnected ν0 hν0Hom hν0Pos D + x) hpair.symm

end ActualQuadraticInfinity

#print actualRRGreenHaarChi_infinite_quadratic_increment
#print axioms actualRRGreenHaarChi_infinite_quadratic_increment
#print axioms actualRRCanonicalDegree_from_existingS3B
end ArithCoh.Faltings.RiemannRochConstruction
