import RequestProject.FaltingsTalk.X0NCusps
import RequestProject.FaltingsTalk.ArakelovTwist

/-! # Faltings talk §4, M5(c): the quantitative estimate in `N`, as a cited Prop

The talk (§4, "programmatic role") says only that estimates for `ω²` and the cusp
intersections in terms of `N` and `g ≍ N` are derived. It states no formula. The formula below is
taken from the literature, NOT from the talk.
-/

noncomputable section
set_option autoImplicit false
open NumberField Filter
open ArithCoh.Faltings ArithCoh.Faltings.Noether ArithCoh.Faltings.RiemannRochConstruction

namespace ArithCoh.FaltingsTalk

/-- A family of model packages, one for each prime `N ≡ 1 mod 12`, each with its normalization. -/
abbrev X0NModelFamily : Type 1 :=
  ∀ N : ℕ, N.Prime → N % 12 = 1 → Σ g : ℕ, Σ Nrm : FaltingsModuliNormalization g,
    X0NArakelovModel Nrm N

/-- The surface of the family member at `N`. -/
abbrev X0NModelFamily.surface (fam : X0NModelFamily) (N : ℕ) (hp : N.Prime) (h12 : N % 12 = 1) :
    FaltingsModuliSurface ℚ :=
  (fam N hp h12).2.2.X

/-- **Named Prop (literature; NOT the talk; NOT proved): `ω̂² = 3g log N + o(g log N)`.**
For the regular models of `X₀(N)`, with `ω̂` carrying the Arakelov metric (the repo's
`faltingsCanonicalOmegaHat`, paired by the canonical pairing `canonPair`, as in M3), and with
`g = genus` of `X₀(N)`:
  for every `ε > 0` and all large prime `N ≡ 1 mod 12`, `|ω̂² − 3g log N| ≤ ε g log N`.
Source: A. Abbes, E. Ullmo, *À propos de la conjecture de Manin pour les courbes elliptiques
modulaires*, Compositio Math. 103 (1996); completed by P. Michel, E. Ullmo, *Points de petite
hauteur sur les courbes modulaires X₀(N)*, Invent. Math. 131 (1998). They treat squarefree `N`
prime to 6; primes `N ≡ 1 mod 12` are a subcase. (Attribution and hypotheses FROM MEMORY,
VERIFY.)
Why not proved: it needs the spectral theory of `Γ₀(N)` (Eisenstein series constant terms,
Rankin–Selberg and the Petersson norms of newforms). None of this is in the repo or Mathlib.
Anti-vacuity: it is a statement about the given family. The package cannot certify that
`fam N` IS the model of `X₀(N)`, because `X₀(N)` is not formalized. So it is meaningful only for
that family, and it is not claimed for others. For the true family it is a theorem (cited). It
is not trivially true: it fixes the leading constant 3, and fails, e.g., for any family with
bounded `ω̂²`. -/
def AbbesUllmoOmegaSqAsymptotic (fam : X0NModelFamily) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (hp : N.Prime) (h12 : N % 12 = 1),
    |(canonPair (fam.surface N hp h12)).pair (faltingsCanonicalOmegaHat (fam.surface N hp h12))
        (faltingsCanonicalOmegaHat (fam.surface N hp h12)) -
      3 * (ArakelovOmegaMetric.genus (fam.surface N hp h12).C : ℝ) * Real.log N| ≤
      ε * (ArakelovOmegaMetric.genus (fam.surface N hp h12).C : ℝ) * Real.log N

end ArithCoh.FaltingsTalk
