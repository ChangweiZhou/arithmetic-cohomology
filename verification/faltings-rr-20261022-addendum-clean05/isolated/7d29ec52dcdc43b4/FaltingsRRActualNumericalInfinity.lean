import FaltingsRRActualFiniteSignedNorm
import FaltingsActualNativeInfinityHaar
import Mathlib.Tactic.Ring

/-! DECLARATION-BOUNDARY SPLIT.
The complete FixedGeometricFamily section is copied byte-for-byte from the
pinned FaltingsRRActualWholeInfinity owner. Its original signed norm, native
Euler exponent, Haar expression, and weighted numerical increment are unchanged.
Canonical degree and the quadratic intersection rewrite remain in WholeInfinity. -/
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

section FixedGeometricFamily
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C w.embedding (complexLine C w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)

/-- The exponent belongs to the same original signed arithmetic O(D). -/
abbrev actualRRGeometricEuler (D : (wholeInfinityLines% actualRRDivisor) C) : ℝ :=
  (originalHRRank C ((wholeInfinityLines% actualRRDivisorSheaf) C hregular hdim D) 0 : ℝ) -
    originalHRRank C ((wholeInfinityLines% actualRRDivisorSheaf) C hregular hdim D) 1

/-- The fixed Green-defined family. The finite factor is the original
signed insertion fold, not an independently supplied family ν_D. -/
def actualRRGreenLambdaNorm (D : (wholeInfinityLines% actualRRDivisor) C)
    (w : InfinitePlace K) :
    pointLambda C w.embedding (complexLine C w.embedding
      ((wholeInfinityLines% actualRRDivisorSheaf) C hregular hdim D)) → ℝ :=
  fun x => Real.exp (-D.2 w * actualRRGeometricEuler C hregular hdim D) *
    actualRRFiniteSignedNorm (C := C) (σ := w.embedding) (hSmooth := hSmooth)
      (P := P w) (A := A w) (hConnected := hConnected w)
      (hregular := hregular) (hdim := hdim)
      (ν0 := ν0 w) (hν0Hom := hν0Hom w) (hν0Pos := hν0Pos w) D.1 x

theorem actualRRGreenLambdaNorm_pos (D : (wholeInfinityLines% actualRRDivisor) C)
    (w : InfinitePlace K) (x) (hx : x ≠ 0) :
    0 < actualRRGreenLambdaNorm C hregular hdim hSmooth
      P A hConnected ν0 hν0Hom hν0Pos D w x := by
  exact mul_pos (Real.exp_pos _) (actualRRFiniteSignedNorm_pos (C := C) (σ := w.embedding) (hSmooth := hSmooth)
    (P := P w) (A := A w) (hConnected := hConnected w)
    (hregular := hregular) (hdim := hdim)
    (ν0 := ν0 w) (hν0Hom := hν0Hom w) (hν0Pos := hν0Pos w) D.1 x hx)

theorem actualRRGreenLambdaNorm_smul (D : (wholeInfinityLines% actualRRDivisor) C)
    (w : InfinitePlace K) (c : ℂ) (x) :
    actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
        D w (c • x) =
      ‖c‖ * actualRRGreenLambdaNorm C hregular hdim hSmooth
        P A hConnected ν0 hν0Hom hν0Pos D w x := by
  unfold actualRRGreenLambdaNorm
  rw [actualRRFiniteSignedNorm_smul]
  ring

/-- This is the original H0/H1 Haar expression, including both torsion
cardinalities and the rank-weighted base covolume correction. -/
def actualRRGreenHaarChi (D : (wholeInfinityLines% actualRRDivisor) C) : ℝ :=
  (wholeInfinityHaar% originalPointNormHaarChi) C
    ((wholeInfinityLines% actualRRDivisorSheaf) C hregular hdim D)
    ((wholeInfinityLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D)
    (actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D)

/-- Pointwise action on the SAME fixed family, displayed in equal finite
carriers so that no new determinant-line comparison or isometry is assumed. -/
theorem actualRRGreenLambdaNorm_infinite_action
    (d : (wholeInfinityLines% actualRRPrime) C →₀ ℤ)
    (r : InfinitePlace K → ℝ) (v w : InfinitePlace K) (t : ℝ) (x) :
    actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
        (d, fun z => r z + if z = v then t else 0) w x =
      Real.exp (-(if w = v then t else 0) *
          actualRRGeometricEuler C hregular hdim (d, r)) *
        actualRRGreenLambdaNorm C hregular hdim hSmooth
          P A hConnected ν0 hν0Hom hν0Pos (d, r) w x := by
  unfold actualRRGreenLambdaNorm
  change Real.exp (-(r w + if w = v then t else 0) *
      actualRRGeometricEuler C hregular hdim (d, r)) * _ = _
  rw [show -(r w + if w = v then t else 0) *
      actualRRGeometricEuler C hregular hdim (d, r) =
        -(if w = v then t else 0) * actualRRGeometricEuler C hregular hdim (d, r) +
          -r w * actualRRGeometricEuler C hregular hdim (d, r) by ring,
    Real.exp_add, mul_assoc]

/-- Complete numerical infinity increment on the one actual Green family.
There is no ν_D argument and no finite κ/δ input to this calculation. -/
theorem actualRRGreenHaarChi_infinite_increment
    (σ : K →+* ℂ) (hGI : GeometricallyIrreducible (genericFibreMap C))
    (D : (wholeInfinityLines% actualRRDivisor) C) (v : InfinitePlace K) (t : ℝ) :
    actualRRGreenHaarChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
        (D + infiniteFibre ((wholeInfinityLines% actualRRPrime) C) (InfinitePlace K) v t) =
      actualRRGreenHaarChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D +
        (v.mult : ℝ) * t *
          ((∑ p ∈ D.1.support, (D.1 p : ℝ) *
              (wholeInfinityEuler% actualRRPrimeGenericDegree) C hregular hdim p) +
            1 - (Module.finrank K (HR (baseHom (genericFibreMap C))
              (SheafOfModules.unit (genericFibre C).ringCatSheaf) 1) : ℝ)) := by
  rcases D with ⟨d, r⟩
  have h := actualOriginalDivisorHaarChi_infiniteRescale C hregular hdim σ hSmooth hGI
    (d, r) (actualRRGreenLambdaNorm C hregular hdim hSmooth
      P A hConnected ν0 hν0Hom hν0Pos (d, r))
    (actualRRGreenLambdaNorm_pos C hregular hdim hSmooth
      P A hConnected ν0 hν0Hom hν0Pos (d, r)) v t
  have hnorm :
      actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
          (d, fun z => r z + if z = v then t else 0) =
        (fun w x => Real.exp (-(if w = v then t else 0) *
            actualRRGeometricEuler C hregular hdim (d, r)) *
          actualRRGreenLambdaNorm C hregular hdim hSmooth
            P A hConnected ν0 hν0Hom hν0Pos (d, r) w x) := by
    funext w x
    exact actualRRGreenLambdaNorm_infinite_action C hregular hdim hSmooth
      P A hConnected ν0 hν0Hom hν0Pos d r v w t x
  have hD : (d, r) + infiniteFibre ((wholeInfinityLines% actualRRPrime) C)
      (InfinitePlace K) v t = (d, fun z => r z + if z = v then t else 0) := by
    apply Prod.ext
    · change d + 0 = d
      exact add_zero d
    · rfl
  rw [hD]
  unfold actualRRGreenHaarChi
  rw [hnorm]
  exact h

end FixedGeometricFamily

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRGreenLambdaNorm
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRGreenHaarChi
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRGreenHaarChi_infinite_increment
