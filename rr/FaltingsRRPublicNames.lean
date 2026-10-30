import FaltingsRRFinalTheorem

/-! # Public names for the Faltings–Riemann–Roch divisor carrier (roadmap M0(a))

The divisor carrier of `faltingsRiemannRoch` is declared `private` in
`FaltingsRRActualSignedDivisorLines` (`actualRRPrime`, `actualRRDivisor`,
`actualRRDivisorSheaf`). This file gives them public names:

* `ArithCoh.Faltings.RR.Prime C`: the codimension-one points of `C.X`. This is the
  same type as the private `actualRRPrime C`, restated (both are reducible).
* `ArithCoh.Faltings.RR.Divisor C`: formal Arakelov divisors on those primes. This is
  the same type as the private `actualRRDivisor C`, restated (both are reducible).
* `ArithCoh.Faltings.RR.divisorSheaf C hregular hdim D`: the underlying algebraic
  line sheaf O(D). It is the private `actualRRDivisorSheaf` itself. This is the one
  private-name lookup of this file; it exists so that downstream files need none.
* `ArithCoh.Faltings.RR.riemannRoch`: `faltingsRiemannRoch` restated with these names
  only. It drops the unused `σ : K →+* ℂ` hypothesis (an embedding always exists).

The restatement is proved by the existing theorem, so its elaboration checks that the
public names agree definitionally with the private ones.

Scope (roadmap decision 0.1): this is divisor-level RR for the λ-norm defined by
insertion (axioms (ii) and (iii) along `d.support.toList`, from a free `ν0`), for
every smooth area density `A`. It is not Faltings' Theorem 1/Theorem 3 metric.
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

/- The single bridge to the private divisor sheaf (the other two names are restated). -/
local macro "publicNamesSignedLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RR
variable {K : Type} [Field K] [NumberField K]

/-- The prime divisors of the arithmetic surface: points of `C.X` whose stalk has
Krull dimension one. Same type as the private `actualRRPrime C`. -/
abbrev Prime (C : ProjectiveFlatRelativeCurve K) : Type :=
  {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1}

/-- Formal Arakelov divisors: an integral finite part on `RR.Prime C` and a real
coefficient at every infinite place. Same type as the private `actualRRDivisor C`. -/
abbrev Divisor (C : ProjectiveFlatRelativeCurve K) : Type :=
  FormalArakelovDivisor (RR.Prime C) (InfinitePlace K)

/-- The underlying algebraic line sheaf O(D) of a divisor (the infinite part does
not change it): the private `actualRRDivisorSheaf`. -/
abbrev divisorSheaf (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (D : RR.Divisor C) : C.X.Modules :=
  (publicNamesSignedLines% actualRRDivisorSheaf) C hregular hdim D

section RiemannRoch
variable (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding

/-- **Line-bundle Faltings–Riemann–Roch, public form.** For the insertion-defined
Green–Haar χ (`actualRRGreenHaarChi`), the Arakelov pairing `actualRRIntersection`
and κ_ω = `actualRRLineBundleCanonicalPairing`:
χ D = (D·D − κ_ω D)/2 + χ 0.

Hypotheses: `hregular`, `hdim` (X regular of dimension ≤ 2), `hSmooth` (smooth generic
fibre), `hGI` (geometrically irreducible generic fibre), a frame partition `P`, a smooth
area density `A` at every infinite place, a homogeneous positive `ν0` on λ(O), and an
auxiliary divisor `omega_rel` with `eOmega : O(omega_rel) ≅ omegaAdj C`. -/
theorem riemannRoch
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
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
    (omega_rel : RR.Divisor C₀)
    (eOmega : RR.divisorSheaf C₀ hregular hdim omega_rel ≅ omegaAdj C)
    (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (D : RR.Divisor C₀) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos D =
      ((actualRRIntersection C₀ hregular hdim hSmooth P A
          (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)).pair D D -
        actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A
          (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
          omega_rel eOmega D) / 2 +
      actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos 0 :=
  faltingsRiemannRoch C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos omega_rel eOmega
    (Classical.arbitrary (K →+* ℂ)) hGI D

end RiemannRoch

end ArithCoh.Faltings.RR
