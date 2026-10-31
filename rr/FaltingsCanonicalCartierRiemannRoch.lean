import FaltingsCanonicalCartierProof

/-! # Roadmap M2 (Lane K): unconditional `omega_rel`, `eOmega` and line-bundle RR

With `frrCanonical_everyLineIsDivisorial` the hypothesis of `FaltingsCanonicalCartierDivisor` is
discharged:

* `frrCanonical_omegaCartier`: `∃ D, D.2 = 0 ∧ Nonempty (RR.divisorSheaf C₀ hregular hdim D ≅ omegaAdj C)`;
* `frrCanonicalOmegaRel`, `frrCanonicalEOmega`: the auxiliary inputs of `RR.riemannRoch`;
* `frrCanonical_riemannRoch`: `RR.riemannRoch` with `omega_rel := frrCanonicalOmegaRel`,
  `eOmega := frrCanonicalEOmega`. Its hypotheses are those of `RR.riemannRoch` without
  `omega_rel`/`eOmega`: `IsIntegral C.X`, `hregular`, `hdim`, `hSmooth`, `P`, `A`, `ν0`,
  `hν0Hom`, `hν0Pos`, `hGI`.
-/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.Faltings.Calculus
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open ArithCoh.Projective ArithCoh.Mumford.ExternalTensorSections
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical BigOperators TensorProduct

namespace ArithCoh.Faltings.CanonicalCartier
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- **M2.** A Cartier divisor of `ω = omegaAdj C`, with zero infinite part. -/
theorem frrCanonical_omegaCartier :
    ∃ D : RR.Divisor C.toProjectiveFlatRelativeCurve, D.2 = 0 ∧
      Nonempty (RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim D ≅ omegaAdj C) :=
  frrCanonical_omegaCartier_finite_of_divisorial C hregular hdim
    (frrCanonical_everyLineIsDivisorial C.toProjectiveFlatRelativeCurve hregular hdim)

/-- The canonical auxiliary divisor `omega_rel` (infinite part `0`). -/
def frrCanonicalOmegaRel : RR.Divisor C.toProjectiveFlatRelativeCurve :=
  frrCanonicalOmegaRelOf C hregular hdim
    (frrCanonical_everyLineIsDivisorial C.toProjectiveFlatRelativeCurve hregular hdim)

theorem frrCanonicalOmegaRel_infinite : (frrCanonicalOmegaRel C hregular hdim).2 = 0 :=
  frrCanonicalOmegaRelOf_infinite C hregular hdim _

/-- The comparison `eOmega : O(omega_rel) ≅ omegaAdj C`. -/
def frrCanonicalEOmega :
    RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim
        (frrCanonicalOmegaRel C hregular hdim) ≅ omegaAdj C :=
  frrCanonicalEOmegaOf C hregular hdim _

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding

/-- **Line-bundle Faltings–Riemann–Roch, with `omega_rel` and `eOmega` instantiated.**
χ D = (D·D − κ_ω D)/2 + χ 0 for the insertion-defined Green–Haar χ, where κ_ω is computed with
`frrCanonicalOmegaRel`/`frrCanonicalEOmega`. Hypotheses: `IsIntegral C.X`, `hregular`, `hdim`,
`hSmooth`, `P`, `A`, `ν0`, `hν0Hom`, `hν0Pos`, `hGI` (scope as in `RR.riemannRoch`). -/
theorem frrCanonical_riemannRoch
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C₀ w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C₀ w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (ν0 : ∀ w : InfinitePlace K,
      pointLambda C₀ w.embedding (complexLine C₀ w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
    (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
    (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (D : RR.Divisor C₀) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos D =
      ((actualRRIntersection C₀ hregular hdim hSmooth P A
          (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)).pair D D -
        actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A
          (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
          (frrCanonicalOmegaRel C hregular hdim) (frrCanonicalEOmega C hregular hdim) D) / 2 +
      actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos 0 :=
  RR.riemannRoch C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos
    (frrCanonicalOmegaRel C hregular hdim) (frrCanonicalEOmega C hregular hdim) hGI D

end ArithCoh.Faltings.CanonicalCartier
