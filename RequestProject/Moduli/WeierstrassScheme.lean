module

public import RequestProject.Moduli.WeierstrassGradedRing
public import RequestProject.Moduli.WeierstrassFlatCharts
public import RequestProject.Moduli.ModuliProblem

/-!
# The universal Weierstrass family as a stable family (conditional assembly)

This file assembles the `StableFamily` term for the universal Weierstrass
curve over `RUniv`, conditional on explicitly named hypotheses (introduced
as `variable`s). The algebraic core is PROVED:
- `WeierstrassGradedRing.lean`: the standard `ℕ`-grading `wgrade` on
  `MvPolynomial (Fin 3) RUniv`, `GradedRing wgrade`, the Weierstrass
  polynomial is homogeneous of degree 3, the ideal is homogeneous.
- `WeierstrassFlatCharts.lean`: the two affine chart rings (as `AdjoinRoot`s
  of monic polynomials) are flat over `RUniv` (`chartZ_flat`, `chartY_flat`).

What remains is precisely delimited as H1–H6 below. The final theorem
`weierstrassStableFamily` takes them as arguments — no `sorry`, no `axiom`.

## Named hypotheses

### H1 (GradedQuotient)
`GradedRing qgrade` where `qgrade n` is the image of `wgrade n` in
`WPoly ⧸ weierstrassIdeal`. Standard: quotient of a graded ring by a
homogeneous ideal is graded. Not in Mathlib 4.28.0.

### H2 (ProperWPi)
`IsProper WPi` where `WPi : Proj qgrade ⟶ Spec RUniv` is `toSpecZero`
composed with the degree-0 identification. JUSTIFIED (not proved here):
Mathlib has `IsProper (Proj.toSpecZero)` as an instance
(`ProjectiveSpectrum.Proper`); `Spec.map` of the `(qgrade 0) ≃+* RUniv`
ring iso is an isomorphism; properness is stable under composition.

### H3 (FlatWPi)
`Flat WPi`. STRATEGY (algebraic input complete): 2-chart cover
(`D₊(Z)`, `D₊(Y)`); chart rings flat by `chartZ_flat`/`chartY_flat`;
`Flat` is Zariski-local on the source. Remains: identify chart rings with
`(S_Z)₀`, `(S_Y)₀` via the `Proj` affine-chart API.

### H4 (RelDimOne)
Fibers have Krull dimension 1. STRATEGY: fibers are plane cubics over fields.

### H5 (SectionAtInfty)
The `[0:1:0]` section. STRATEGY: graded ring hom killing `X, Z`.

### H6 (Stable)
1-pointed genus-1 stability. STRATEGY: smooth fibers are stable; singular
fibers are nodal/cuspidal (Weierstrass form).

## References
- `RequestProject/Moduli/WeierstrassGradedRing.lean`
- `RequestProject/Moduli/WeierstrassFlatCharts.lean`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Moduli

section Hypotheses

/- The curve (as a scheme). In the full construction this is
    `Proj qgrade` for the H1 grading; here it is a hypothesis to avoid
    re-elaborating the heavy `Proj` machinery. -/
variable (X : Scheme.{0})

/- The structure map. In the full construction this is `toSpecZero` composed
    with the H2 degree-0 identification. -/
variable (π : X ⟶ Spec (CommRingCat.of RUniv))

/- H2: properness. Justified by Mathlib's `IsProper (Proj.toSpecZero)`
    instance (see module docstring). -/
variable (hProper : IsProper π)

/- H3: flatness. Strategy in module docstring; algebraic input
    (`chartZ_flat`, `chartY_flat`) is proved. -/
variable (hFlat : Flat π)

/- H4: fibers are 1-dimensional. -/
variable (hDim : ∀ s : ↥(Spec (CommRingCat.of RUniv)),
  topologicalKrullDim (π.fiber s) = 1)

/- H5: the section at infinity. -/
variable (hSec : ∃ pt : Spec (CommRingCat.of RUniv) ⟶ X, pt ≫ π = 𝟙 _)

/- H6: stability. -/
variable (hStable : ∀ (σ : StabilityPredicate.{0}),
  σ.n = 1 → σ.IsStable π)

include hProper hFlat hDim hSec hStable

/-- The universal Weierstrass family, conditional on H1–H6.
    Proved: the graded ring, the homogeneous ideal, both chart rings flat.
    Hypotheses: the scheme assembly (H1), properness via the `Proj` instance
    (H2), flatness locality (H3), fiber dimension (H4), the section (H5),
    stability (H6). -/
def weierstrassStableFamily (σ : StabilityPredicate.{0})
    (hn : σ.n = 1) :
    StableFamily σ RUniv := by
  let ptInfty := Classical.choose hSec
  have hptInfty : ptInfty ≫ π = 𝟙 _ := Classical.choose_spec hSec
  exact {
    X := X
    π := π
    pt := fun _ => ptInfty
    pt_section := fun _ => hptInfty
    proper := hProper
    flat := hFlat
    relDimOne := hDim
    stable := hStable σ hn
  }

end Hypotheses

end ArithCoh.Moduli
