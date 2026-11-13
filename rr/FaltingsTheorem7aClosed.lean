import FaltingsA02GenusOneSection
import FaltingsArakelovAlgebraicMeromorphicLocalFormPoints

/-! # Theorem 7(a) at genus one, with M5b discharged

`faltingsTheorem7a_genusOne` (rr/FaltingsA02GenusOneSection.lean, Deligne session A02G) proves
`⟨ω_X, ω_X⟩ = 0` from minimality, genus one and the horizontal balance `hM5b` of every principal
divisor. Here `hM5b` is produced from M5b in the form
`arakelovPrincipal_pair_eq_zero_of_uniformizer` (rr/FaltingsArakelovAlgebraicMeromorphicLocalFormPoints.lean):
`(div̂ f, D) = 0` for the built pairing `ArakelovPairingSpec.actual`, specialised to `D = p` a horizontal
prime, where `(div̂ f, p)` is the balance row (`arakelovPrincipal_pair_finitePrime`).

Remaining inputs: `hmin`, `hgen`, the algebraic Prop `ArakelovComplexPointUniformizer X.C₀`
and the in-support balance `hS` (for every `f`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open ArithCoh.Faltings.RR

namespace ArithCoh.Faltings.Noether

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- **M5b ⇒ the horizontal balance** of every principal divisor on a moduli surface. -/
theorem faltingsModuli_horizontalBalance_of_uniformizer
    (hP : ArakelovComplexPointUniformizer X.C₀)
    (f : X.C₀.X.functionFieldˣ)
    (hS : ∀ p : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = ⊥ →
      p ∈ (actualRRFiniteOrdDivisor X.C₀ X.regular f).support →
        arakelovPrincipalRow X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X) X.connected f p = 0) :
    ArakelovPrincipalHorizontalBalance X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
      X.connected f := by
  intro p _
  have h := arakelovPrincipal_pair_eq_zero_of_uniformizer X.C₀ X.regular X.dim X.smooth
    (N.P K X) (N.A K X) X.connected hP
    (ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X) X.connected)
    f hS (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)
  rw [arakelovPrincipal_pair_finitePrime] at h
  exact h

/-- **Theorem 7(a) at genus one, closed**: `⟨ω_X, ω_X⟩ = 0` from minimality, genus one,
`ArakelovComplexPointUniformizer` and the in-support balance `hS`. -/
theorem faltingsTheorem7a_genusOne_closed (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X 1)
    (hP : ArakelovComplexPointUniformizer X.C₀)
    (hS : ∀ f : X.C₀.X.functionFieldˣ, ∀ p : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = ⊥ →
      p ∈ (actualRRFiniteOrdDivisor X.C₀ X.regular f).support →
        arakelovPrincipalRow X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X) X.connected f p = 0) :
    (faltingsModuliPairing N X).pair (frrCanonicalOmegaRel X.C X.regular X.dim)
      (frrCanonicalOmegaRel X.C X.regular X.dim) = 0 :=
  faltingsTheorem7a_genusOne N X hmin hgen
    (fun f => faltingsModuli_horizontalBalance_of_uniformizer N X hP f (hS f))

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Faltings.Noether.faltingsModuli_horizontalBalance_of_uniformizer
#print axioms ArithCoh.Faltings.Noether.faltingsTheorem7a_genusOne_closed
