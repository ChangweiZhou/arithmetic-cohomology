import FaltingsRRVerticalOwnCoordinateCovolume
import FaltingsRRVerticalOwnCoordinateDeterminant
import Mathlib.Analysis.SpecialFunctions.Log.Basic
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean
open scoped Classical BigOperators
local macro "weightedVerticalCov%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateCovolume
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "weightedVerticalMatrix%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateDeterminant
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)
  (N : C.X.Modules) (hN : LocallyRankOne N)
local notation "M" => originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN
local notation "A" q:arg =>
  (weightedVerticalMatrix% verticalOwnMatrix) C hregular hdim x v hx N hN q
local notation "J" q:arg =>
  (weightedVerticalCov% verticalOwnJ) C hregular hdim x v hx N hN q

/-- The Jacobian already appearing in original Haar chi, on its unchanged
coordinate matrix. No metric compatibility is assumed or proved here. -/
private theorem verticalOriginalJ_weightedNorm (q : Fin 2) :
    J q = ∏ w : InfinitePlace K, ‖w.embedding (A q).det‖ ^ w.mult := by
  change |LinearMap.det (originalHRMixedCoordinateMap C M q (A q))| = _
  rw [originalHRMixedCoordinateMap_det]
  simp only [InfinitePlace.norm_embedding_eq]

private theorem verticalOriginalJ_weightedLog (q : Fin 2) :
    Real.log (J q) = ∑ w : InfinitePlace K,
      (w.mult : ℝ) * Real.log ‖w.embedding (A q).det‖ := by
  rw [verticalOriginalJ_weightedNorm C hregular hdim x v hx N hN q]
  have hn : ∀ w : InfinitePlace K, ‖w.embedding (A q).det‖ ≠ 0 := by
    intro w
    rw [InfinitePlace.norm_embedding_eq]
    exact ne_of_gt (InfinitePlace.pos_iff.mpr
      ((weightedVerticalMatrix% verticalOwnMatrix_det_ne_zero)
        C hregular hdim x v hx N hN q))
  rw [Real.log_prod (fun w _ => pow_ne_zero _ (hn w))]
  simp only [Real.log_pow]

#print axioms verticalOriginalJ_weightedNorm
#print axioms verticalOriginalJ_weightedLog
end ArithCoh.Faltings.RiemannRochConstruction
