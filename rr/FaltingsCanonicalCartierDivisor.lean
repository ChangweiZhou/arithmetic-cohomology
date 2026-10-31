import FaltingsRRPublicNames
import FaltingsCanonicalCartierLocal
import FaltingsCanonicalCartierGauge

/-! # Roadmap M2 (Lane K): a Cartier divisor for ω, reduced to one named statement

Goal of M2: supply `omega_rel` and `eOmega` of `ArithCoh.Faltings.RR.riemannRoch`, i.e.
`∃ D : RR.Divisor C, Nonempty (RR.divisorSheaf C hregular hdim D ≅ omegaAdj C)`.

`omegaAdj C = det(N) ⊗ ι^*ω_{ℙⁿ}` is a determinant-cocycle line, not a restricted twist, so the
route through a hyperplane section (roadmap route (ii)) does not apply to its first factor. The
chosen route (i) is "every invertible sheaf on the regular integral surface is some `O(D)`".
This file isolates exactly that step as the named statement
`FrrCanonicalEveryLineIsDivisorial` and proves everything that follows from it:

* `frrCanonical_omegaCartier_of_divisorial`: the M2 goal, given the statement;
* `frrCanonical_omegaCartier_finite_of_divisorial`: the same with all infinite coefficients equal to `0`
  (`frrCanonical_divisorSheaf_finitePart`: `O(D)` only sees the finite part);
* `frrCanonicalOmegaRelOf`, `frrCanonicalEOmegaOf` and `frrCanonical_riemannRoch_of_divisorial`: the instantiated
  line-bundle Riemann–Roch, with `omega_rel` and `eOmega` no longer free.

Conditional theorems; their only extra hypothesis is `H : FrrCanonicalEveryLineIsDivisorial …`.
`H` is proved in `FaltingsCanonicalCartierProof` (`frrCanonical_everyLineIsDivisorial`), and the
unconditional statements (`frrCanonical_omegaCartier`, `frrCanonicalOmegaRel`, `frrCanonicalEOmega`,
`frrCanonical_riemannRoch`) are in `FaltingsCanonicalCartierRiemannRoch`.
No sorry, no axiom, no private-name lookup.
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

/-- **The isolated hard step of M2 (Weil = Cartier on the regular surface, in the form used by
`RR.divisorSheaf`).** Every locally rank-one module sheaf on `C.X` is isomorphic to the divisor
sheaf `O(D)` of some divisor `D` on the codimension-one points.

Mathematically true for `C.X` integral, regular, of dimension ≤ 2 (stalks are UFDs:
`frrCanonical_stalk_uniqueFactorization`); a proof plan with sizes is in `M2_PROBE.md`. -/
def FrrCanonicalEveryLineIsDivisorial (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2) : Prop :=
  ∀ L : C.X.Modules, LocallyRankOne L →
    ∃ D : RR.Divisor C, Nonempty (RR.divisorSheaf C hregular hdim D ≅ L)

/-- `O(D)` depends only on the finite part of `D`: the infinite coefficients may be set to `0`. -/
theorem frrCanonical_divisorSheaf_finitePart (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2) (D : RR.Divisor C) :
    RR.divisorSheaf C hregular hdim ((D.1, 0) : RR.Divisor C) =
      RR.divisorSheaf C hregular hdim D :=
  rfl

section Omega
variable (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- **M2, conditional on the isolated step.** A Cartier divisor of `ω = omegaAdj C` exists. -/
theorem frrCanonical_omegaCartier_of_divisorial
    (H : FrrCanonicalEveryLineIsDivisorial C.toProjectiveFlatRelativeCurve hregular hdim) :
    ∃ D : RR.Divisor C.toProjectiveFlatRelativeCurve,
      Nonempty (RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim D ≅ omegaAdj C) :=
  H (omegaAdj C) (omegaAdj_locallyRankOne C)

/-- **M2 with free infinite components set to `0`.** -/
theorem frrCanonical_omegaCartier_finite_of_divisorial
    (H : FrrCanonicalEveryLineIsDivisorial C.toProjectiveFlatRelativeCurve hregular hdim) :
    ∃ D : RR.Divisor C.toProjectiveFlatRelativeCurve, D.2 = 0 ∧
      Nonempty (RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim D ≅ omegaAdj C) := by
  obtain ⟨D, ⟨e⟩⟩ := frrCanonical_omegaCartier_of_divisorial C hregular hdim H
  exact ⟨(D.1, 0), rfl, ⟨e⟩⟩

/-- The canonical auxiliary divisor `omega_rel` (finite part only), given the isolated step. -/
def frrCanonicalOmegaRelOf
    (H : FrrCanonicalEveryLineIsDivisorial C.toProjectiveFlatRelativeCurve hregular hdim) :
    RR.Divisor C.toProjectiveFlatRelativeCurve :=
  (frrCanonical_omegaCartier_finite_of_divisorial C hregular hdim H).choose

theorem frrCanonicalOmegaRelOf_infinite
    (H : FrrCanonicalEveryLineIsDivisorial C.toProjectiveFlatRelativeCurve hregular hdim) :
    (frrCanonicalOmegaRelOf C hregular hdim H).2 = 0 :=
  (frrCanonical_omegaCartier_finite_of_divisorial C hregular hdim H).choose_spec.1

/-- The comparison `eOmega : O(omega_rel) ≅ omegaAdj C`, given the isolated step. -/
def frrCanonicalEOmegaOf
    (H : FrrCanonicalEveryLineIsDivisorial C.toProjectiveFlatRelativeCurve hregular hdim) :
    RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim
        (frrCanonicalOmegaRelOf C hregular hdim H) ≅ omegaAdj C :=
  (frrCanonical_omegaCartier_finite_of_divisorial C hregular hdim H).choose_spec.2.some

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding

/-- **Line-bundle Faltings–Riemann–Roch with `omega_rel`, `eOmega` instantiated.**
Hypotheses: those of `RR.riemannRoch` without `omega_rel`/`eOmega`, plus the isolated step `H`. -/
theorem frrCanonical_riemannRoch_of_divisorial
    (H : FrrCanonicalEveryLineIsDivisorial C.toProjectiveFlatRelativeCurve hregular hdim)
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
          (frrCanonicalOmegaRelOf C hregular hdim H) (frrCanonicalEOmegaOf C hregular hdim H) D) / 2 +
      actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos 0 :=
  RR.riemannRoch C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos
    (frrCanonicalOmegaRelOf C hregular hdim H) (frrCanonicalEOmegaOf C hregular hdim H) hGI D

end Omega

end ArithCoh.Faltings.CanonicalCartier
