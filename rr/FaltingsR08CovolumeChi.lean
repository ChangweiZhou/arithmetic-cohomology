import FaltingsR08                               -- `frrR08H1`, the section variables of `FaltingsR08LevelCore`
import RequestProject.Deligne.FRR.R08HaarChi      -- compiled core (worker wF2)
import RequestProject.Deligne.FRR.R08RealPlace

/-! # R08 / X01: `actualRRGreenHaarChi (n • D)` as a covolume and as `deĝ(det H⁰)` (worker wF2)

FRR names at gifted-allen da5b4c3e0 (rr/FaltingsR08.lean:237, field `FaltingsR08LevelCore.covolume_eq`).
All objects are FRR's actual ones: `L = RR.divisorSheaf C₀ hregular hdim (n • D)`, its actual
`H⁰ = HR (baseHom C₀.f) L 0` and `H¹ = frrR08H1 C₀ hregular hdim (n • D)`, FRR's own generic bases
`originalHRBasis`, lattice `originalHRMixedLattice`, Haar measure `originalHRZeroHaar` (density
`originalPointHaarDensity` of the Green fold norm `actualRRGreenLambdaNorm`) — no free field.

* **`frrR08_greenHaarChi_eq_detDegree`**: if `H¹(X, O(nD))` is finite,
  `χ'(nD) = deĝ(det H⁰) + log #H⁰_tors − log #H¹`, where
  `deĝ(det H⁰) = −log N(det H⁰_free) − Σ_w m_w log ν_w(ε_w)` (`frrR08DetDegree`).
* **`frrR08_covolume_eq_exp_greenHaarChi`**: if `H¹` is finite,
  `covol(H⁰, ν-Haar) = #H⁰_tors · exp(−χ'(nD) − log #H¹ + rk · log covol O_K)`, `rk = h⁰(X_K, O(nD))`.
  This is `covolume_eq` of `FaltingsR08LevelCore` for FRR's actual H⁰ lattice, with the factor
  `#H⁰_tors` (FRR's field has none: it equals `1` iff `H⁰` is torsion free, which FRR asserts in
  rr/FaltingsRRCorollary.lean:44 but does not prove).

Proof: `actualRRGreenHaarChi` unfolds (definitionally) to FRR's private `originalPointNormHaarChi`,
which is the core's `frrR08HaarChiExpr` at `b0 = originalHRBasis … 0`, `b1 = originalHRBasis … 1`,
`c = originalPointHaarDensity`; `hfin` gives `H¹` torsion (`frrR08_isTorsion_of_finite`).

NOT supplied (and why `covolume_eq` stays a field): `FaltingsR08LevelCore` takes `rk`, `data`,
`lattice` freely and states `covolume_eq` for `pi (data w).vol` on `InfinitePlace K → ℂ^rk`.
(1) For `K` with a real place and `rk > 0` the actual H⁰ lattice cannot be full there
(`ArithCoh.Deligne.FRR.frrR08_not_isZLattice_euclidean_of_isReal`). (2) For totally complex `K`,
identifying `pi (data w).vol` with the transport of `originalHRZeroHaar` needs Theorem 1's metric
on `λ(RΓ(X_w, O(nD))) = det Γ(X_w, O(nD))` to equal `actualRRGreenLambdaNorm` (X02 / T1-N, open in
FRR) plus the frame change `Fin rk → K ⊗ ℝ ≅ Π_w ℂ^rk` (`frrR08_covolume_comap_symm`,
`frrR08MatrixMap_det` give its Jacobian). (3) `H⁰` torsion free (removes `#H⁰_tors`).

Compiled in FRR (only fix: `HR (baseHom C₀.f)` → `HR (baseHom (C₀).f)`, notation-before-`.f`); the
corrected Corollary chain using this adapter is rr/FaltingsR08Corollary.lean.
-/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.RRCorollary
open MeasureTheory
open scoped Classical BigOperators TensorProduct

-- Syntax-only aliases to FRR's private Haar-χ carriers (the pattern of FaltingsRRActualNumericalInfinity).
local macro "r08Coordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "r08Density%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.R08

section CovolumeChi
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance faltingsR08CovolumeTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C.toProjectiveFlatRelativeCurve w.embedding
      (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))

/-- FRR's Green fold norm on `λ(RΓ(X_w, O(nD)))`, with R08's connectedness argument. -/
abbrev frrR08GreenNorm (D : RR.Divisor C₀) :=
  actualRRGreenLambdaNorm C₀ hregular hdim hSmooth P A
    (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) ν0 hν0Hom hν0Pos D

/-- **χ' = deĝ(det H⁰) + log #H⁰_tors − log #H¹** for `O(nD)` once `H¹(X, O(nD))` is finite. -/
theorem frrR08_greenHaarChi_eq_detDegree (D : RR.Divisor C₀) (n : ℕ)
    (hfin : Finite (frrR08H1 C₀ hregular hdim (n • D))) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) ν0 hν0Hom hν0Pos
        (n • D) =
      ArithCoh.Deligne.FRR.frrR08DetDegree
          ((r08Coordinates% originalHRBasis) C₀ (RR.divisorSheaf C₀ hregular hdim (n • D))
            (RR.divisorSheaf_locallyRankOne C₀ hregular hdim (n • D)) 0)
          ((r08Density% originalPointHaarDensity) C₀ (RR.divisorSheaf C₀ hregular hdim (n • D))
            (RR.divisorSheaf_locallyRankOne C₀ hregular hdim (n • D))
            (frrR08GreenNorm C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI (n • D))) +
        Real.log (Nat.card (Submodule.torsion (𝓞 K)
          (HR (baseHom (C₀).f) (RR.divisorSheaf C₀ hregular hdim (n • D)) 0))) -
        Real.log (Nat.card (frrR08H1 C₀ hregular hdim (n • D))) := by
  have hL := RR.divisorSheaf_locallyRankOne C₀ hregular hdim (n • D)
  haveI := (r08Coordinates% originalHRFinite) C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) hL 0
  -- `actualRRGreenHaarChi` → `originalPointNormHaarChi` → `frrR08HaarChiExpr`: definitional.
  exact ArithCoh.Deligne.FRR.frrR08HaarChiExpr_eq_detDegree
    ((r08Coordinates% originalHRBasis) C₀ _ hL 0) ((r08Coordinates% originalHRBasis) C₀ _ hL 1)
    (ArithCoh.Deligne.FRR.frrR08_isTorsion_of_finite _)
    ((r08Density% originalPointHaarDensity_pos) C₀ _ hL _
      (fun w t ht => actualRRGreenLambdaNorm_pos C₀ hregular hdim hSmooth P A _ ν0 hν0Hom hν0Pos
        (n • D) w t ht))

/-- **X01 for FRR's actual H⁰ lattice** (`covolume_eq` of `FaltingsR08LevelCore`, with `#H⁰_tors`):
`covol(H⁰, ν-Haar) = #H⁰_tors · exp(−χ'(nD) − log #H¹ + rk · log covol O_K)`. -/
theorem frrR08_covolume_eq_exp_greenHaarChi (D : RR.Divisor C₀) (n : ℕ)
    (hfin : Finite (frrR08H1 C₀ hregular hdim (n • D))) :
    ZLattice.covolume
        ((r08Coordinates% originalHRMixedLattice) C₀ (RR.divisorSheaf C₀ hregular hdim (n • D))
          (RR.divisorSheaf_locallyRankOne C₀ hregular hdim (n • D)) 0)
        ((r08Density% originalHRZeroHaar) C₀ (RR.divisorSheaf C₀ hregular hdim (n • D))
          (RR.divisorSheaf_locallyRankOne C₀ hregular hdim (n • D))
          (frrR08GreenNorm C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI (n • D))) =
      (Nat.card (Submodule.torsion (𝓞 K)
          (HR (baseHom (C₀).f) (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)) : ℝ) *
        Real.exp (-actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
            (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) ν0 hν0Hom
            hν0Pos (n • D) -
          Real.log (Nat.card (frrR08H1 C₀ hregular hdim (n • D))) +
          (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 : ℝ) *
            Real.log (ArithCoh.Faltings.RR.actualRRBaseCovolume K)) := by
  have hL := RR.divisorSheaf_locallyRankOne C₀ hregular hdim (n • D)
  haveI := (r08Coordinates% originalHRFinite) C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) hL 0
  -- lattice = `range (frrR08CoordMap b0)`, `originalHRZeroHaar = ofReal c • frrR08RefHaar`,
  -- `actualRRBaseCovolume = frrR08BaseCovolume`: all definitional.
  exact ArithCoh.Deligne.FRR.frrR08_covolume_eq_exp_haarChiExpr
    ((r08Coordinates% originalHRBasis) C₀ _ hL 0) ((r08Coordinates% originalHRBasis) C₀ _ hL 1)
    (ArithCoh.Deligne.FRR.frrR08_isTorsion_of_finite _)
    ((r08Density% originalPointHaarDensity_pos) C₀ _ hL _
      (fun w t ht => actualRRGreenLambdaNorm_pos C₀ hregular hdim hSmooth P A _ ν0 hν0Hom hν0Pos
        (n • D) w t ht))

end CovolumeChi
end ArithCoh.Faltings.R08

#print axioms ArithCoh.Faltings.R08.frrR08_greenHaarChi_eq_detDegree
#print axioms ArithCoh.Faltings.R08.frrR08_covolume_eq_exp_greenHaarChi
