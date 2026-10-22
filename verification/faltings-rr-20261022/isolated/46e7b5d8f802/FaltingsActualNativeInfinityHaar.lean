import FaltingsActualNativeDivisorEuler
import RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

/-! SOURCE ONLY / UNCOMPILED. Numerical infinite change on the same original
signed O(D) and its explicitly rescaled original determinant norm. The native
Euler exponent is replaced by the actual geometric degree plus 1 minus the
actual generic unit H1. Both torsion terms and the place multiplicity remain.
The two private Haar-scaling proofs below are copied unchanged from the
accepted weighted_density02 source (which emitted no artifact). This does not
assert a new independent metric-family compatibility premise. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical BigOperators
local macro "originalHaarDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "actualInfinityLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualInfinityEuler%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsActualNativeSignedEuler
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
section ExistingHaarScaling
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

private theorem originalPointNormHaarChi_exp_rescale
    (ν : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding L) → ℝ)
    (hν : ∀ w x, x ≠ 0 → 0 < ν w x)
    (t r : InfinitePlace K → ℝ) :
    (originalHaarDensity% originalPointNormHaarChi) C L hL
        (fun w x => Real.exp (-t w * r w) * ν w x) =
      (originalHaarDensity% originalPointNormHaarChi) C L hL ν +
        ∑ w : InfinitePlace K, (w.mult : ℝ) * t w * r w := by
  have hscaled : ∀ w x, x ≠ 0 →
      0 < Real.exp (-t w * r w) * ν w x := by
    intro w x hx
    exact mul_pos (Real.exp_pos _) (hν w x hx)
  have hlog (w : InfinitePlace K) :
      Real.log (Real.exp (-t w * r w) *
        ν w ((originalHaarDensity% originalPointVolumeElement) C L hL w.embedding)) =
      -t w * r w +
        Real.log (ν w ((originalHaarDensity% originalPointVolumeElement) C L hL w.embedding)) := by
    rw [Real.log_mul (Real.exp_ne_zero _)
      (hν w _ ((originalHaarDensity% originalPointVolumeElement_ne_zero) C L hL w.embedding)).ne',
      Real.log_exp]
  have hsum :
      (∑ w : InfinitePlace K, (w.mult : ℝ) *
        Real.log (Real.exp (-t w * r w) *
          ν w ((originalHaarDensity% originalPointVolumeElement) C L hL w.embedding))) =
      (∑ w : InfinitePlace K, (w.mult : ℝ) *
        Real.log (ν w ((originalHaarDensity% originalPointVolumeElement) C L hL w.embedding))) -
        ∑ w : InfinitePlace K, (w.mult : ℝ) * t w * r w := by
    calc
      _ = ∑ w : InfinitePlace K,
          ((w.mult : ℝ) * Real.log
            (ν w ((originalHaarDensity% originalPointVolumeElement) C L hL w.embedding)) -
            (w.mult : ℝ) * t w * r w) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [hlog]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib]
  rw [(originalHaarDensity% originalPointNormHaarChi_density) C L hL _ hscaled,
    (originalHaarDensity% originalPointNormHaarChi_density) C L hL ν hν, hsum]
  ring

/-- A single actual infinite-place metric change gives its own multiplicity,
not an unweighted or doubled-by-convention logarithm. -/
private theorem originalPointNormHaarChi_exp_rescale_at
    (ν : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding L) → ℝ)
    (hν : ∀ w x, x ≠ 0 → 0 < ν w x)
    (w₀ : InfinitePlace K) (t r : ℝ) :
    (originalHaarDensity% originalPointNormHaarChi) C L hL
        (fun w x => Real.exp (-(if w = w₀ then t else 0) * r) * ν w x) =
      (originalHaarDensity% originalPointNormHaarChi) C L hL ν + (w₀.mult : ℝ) * t * r := by
  classical
  have h := originalPointNormHaarChi_exp_rescale C L hL ν hν
    (fun w => if w = w₀ then t else 0) (fun _ => r)
  simpa only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] using h

end ExistingHaarScaling

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- The original Haar chi of the explicitly norm-rescaled actual signed O(D).
No free genus, degree, Euler equation, or connecting-map comparison is assumed.
Attachment to the normalized-Green metric family uses this very norm and the
existing same-carrier theorem, not an independently postulated norm family. -/
theorem actualOriginalDivisorHaarChi_infiniteRescale
    (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hGI : GeometricallyIrreducible (genericFibreMap C))
    (D : (actualInfinityLines% actualRRDivisor) C)
    (ν : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding
        ((actualInfinityLines% actualRRDivisorSheaf) C hregular hdim D)) → ℝ)
    (hν : ∀ w x, x ≠ 0 → 0 < ν w x)
    (w₀ : InfinitePlace K) (t : ℝ) :
    (originalHaarDensity% originalPointNormHaarChi) C
        ((actualInfinityLines% actualRRDivisorSheaf) C hregular hdim D)
        ((actualInfinityLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D)
        (fun w x => Real.exp (-(if w = w₀ then t else 0) *
          ((originalHRRank C ((actualInfinityLines% actualRRDivisorSheaf) C hregular hdim D) 0 : ℝ) -
            originalHRRank C ((actualInfinityLines% actualRRDivisorSheaf) C hregular hdim D) 1)) *
          ν w x) =
      (originalHaarDensity% originalPointNormHaarChi) C
        ((actualInfinityLines% actualRRDivisorSheaf) C hregular hdim D)
        ((actualInfinityLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D) ν +
      (w₀.mult : ℝ) * t *
        ((∑ p ∈ D.1.support, (D.1 p : ℝ) *
            (actualInfinityEuler% actualRRPrimeGenericDegree) C hregular hdim p) +
          1 - (Module.finrank K (HR (baseHom (genericFibreMap C))
            (SheafOfModules.unit (genericFibre C).ringCatSheaf) 1) : ℝ)) := by
  calc
    _ = (originalHaarDensity% originalPointNormHaarChi) C
          ((actualInfinityLines% actualRRDivisorSheaf) C hregular hdim D)
          ((actualInfinityLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D) ν +
        (w₀.mult : ℝ) * t *
          ((originalHRRank C ((actualInfinityLines% actualRRDivisorSheaf) C hregular hdim D) 0 : ℝ) -
            originalHRRank C ((actualInfinityLines% actualRRDivisorSheaf) C hregular hdim D) 1) :=
      originalPointNormHaarChi_exp_rescale_at C
        ((actualInfinityLines% actualRRDivisorSheaf) C hregular hdim D)
        ((actualInfinityLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D)
        ν hν w₀ t _
    _ = _ := by rw [actualOriginalDivisorEulerRank_finiteDegree C hregular hdim σ hSmooth hGI D]

#print axioms originalPointNormHaarChi_exp_rescale_at
#print axioms actualOriginalDivisorHaarChi_infiniteRescale
end ArithCoh.Faltings.RiemannRochConstruction
