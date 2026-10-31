import FaltingsIfaceModuli

/-! # Minimality of a semi-stable model (no exceptional `(−1)`-curves)

`FaltingsModuliSemistable` (reduced fibres whose singular points are ordinary double points)
does not exclude exceptional curves: blowing up a regular semi-stable `X` at a rational point
of a smooth fibre keeps it regular and semi-stable in that sense, but changes `⟨ω, ω⟩` by
`−log q_v` (Deligne session). Faltings' semi-stable models (pp. 410, 419) have no `(−1)`-curves.
The numerical form used here: every vertical prime `D` has `(D, K) ≥ 0`, where `K` is the
relative canonical divisor (an exceptional curve has `(D, K) = −log q_v < 0`; the converse
direction is not needed by the consumers C01, E08). -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module IsDedekindDomain
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.Faltings.Calculus
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open ArithCoh.Projective ArithCoh.Mumford.ExternalTensorSections
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open scoped Classical BigOperators TensorProduct

namespace ArithCoh.Faltings.Noether

namespace ArithCoh.Faltings.Noether

/-- **Minimality** of `X` (no exceptional curves), numerical form: `(D, K_X) ≥ 0` for every
vertical prime `D`. The finite pairing of a vertical prime does not depend on the archimedean
data in `N`. -/
def FaltingsModuliMinimal {g : ℕ} (N : FaltingsModuliNormalization g)
    {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K) : Prop :=
  ∀ D : RR.Prime X.C₀, (X.C₀.f D.1).asIdeal ≠ ⊥ →
    0 ≤ (faltingsModuliPairing N X).pair
      (finitePrime (RR.Prime X.C₀) (InfinitePlace K) D)
      (frrCanonicalOmegaRel X.C X.regular X.dim)

end ArithCoh.Faltings.Noether
