import FaltingsArakelovComplexPointUniformizer
import FaltingsTheorem7aClosed

/-! # M5b and Theorem 7(a) at genus one with `ArakelovComplexPointUniformizer` discharged

`RR.arakelovComplexPointUniformizer_holds C` (rr/FaltingsArakelovComplexPointUniformizer.lean,
Deligne FRR `CPUPoint`) proves the algebraic Prop `ArakelovComplexPointUniformizer C` for every
`C` with `IsIntegral C.X`. Feeding it as `hP`:

* `RR.arakelovPrincipal_pair_eq_zero_closed`: M5b, `(div̂ f, D) = 0`, from the in-support
  balance `hS` only (`arakelovPrincipal_pair_eq_zero_of_uniformizer` with `hP` discharged);
* `Noether.faltingsTheorem7a_genusOne_principalClosed`: Theorem 7(a) at genus one,
  `⟨ω_X, ω_X⟩ = 0`, from `hmin`, `hgen` and `hS` (`faltingsTheorem7a_genusOne_closed` with `hP`
  discharged).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier

namespace ArithCoh.Faltings.RR

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

local instance arakelovPCTopologyW (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding

variable (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))

/-- **M5b, closed**: `(div̂ f, D) = 0` from the in-support balance `hS` only. -/
theorem arakelovPrincipal_pair_eq_zero_closed
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ)
    (hS : ∀ p : RR.Prime C, (C.f p.1).asIdeal = ⊥ →
      p ∈ (actualRRFiniteOrdDivisor C hregular f).support →
        arakelovPrincipalRow C hregular hdim hSmooth P A hConnected f p = 0)
    (D : RR.Divisor C) :
    S.pair (arakelovPrincipal C hregular hSmooth P A f) D = 0 :=
  arakelovPrincipal_pair_eq_zero_of_uniformizer C hregular hdim hSmooth P A hConnected
    (arakelovComplexPointUniformizer_holds C) S f hS D

end ArithCoh.Faltings.RR

namespace ArithCoh.Faltings.Noether
open ArithCoh.Faltings.RR

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- **Theorem 7(a) at genus one, closed**: `⟨ω_X, ω_X⟩ = 0` from minimality, genus one and the
in-support balance `hS`. -/
theorem faltingsTheorem7a_genusOne_principalClosed (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X 1)
    (hS : ∀ f : X.C₀.X.functionFieldˣ, ∀ p : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = ⊥ →
      p ∈ (actualRRFiniteOrdDivisor X.C₀ X.regular f).support →
        arakelovPrincipalRow X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X) X.connected f p = 0) :
    (faltingsModuliPairing N X).pair (frrCanonicalOmegaRel X.C X.regular X.dim)
      (frrCanonicalOmegaRel X.C X.regular X.dim) = 0 :=
  faltingsTheorem7a_genusOne_closed N X hmin hgen (arakelovComplexPointUniformizer_holds X.C₀) hS

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Faltings.RR.arakelovPrincipal_pair_eq_zero_closed
#print axioms ArithCoh.Faltings.Noether.faltingsTheorem7a_genusOne_principalClosed
