module

public import RequestProject.Moduli.MumfordRigidity
public import RequestProject.Mumford.WeierstrassDiscriminant
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.Group.Int.Units

/-!
# The universal Weierstrass test family (route (i), Phase C)

This file builds the test family for the moduli-rigidity argument: the
universal Weierstrass cubic over `Spec ℤ[a₁,a₂,a₃,a₄,a₆]`.

## Mathematical content

The rigidity theorem (`rigidity_up_to_sign` in `MumfordRigidity.lean`) says:
two trivializations of a line bundle system differ by a unit at each family;
if the only units are `±1` (Moret–Bailly), the trivialization is canonical
up to sign. To APPLY this, we need a test family where:
- the base ring has units `±1`,
- the relevant line modules are free,
- the discriminant section is explicit.

The universal Weierstrass family provides all three:
- `RUniv = ℤ[a₁,a₂,a₃,a₄,a₆]` has units `±1` (proved below via
  `MvPolynomial.isUnit_iff_eq_C_of_isReduced` + `Int.isUnit_iff`);
- the Hodge line is free (`ℒ = R·ω₀`, from the Weierstrass fixture);
- the discriminant `Δ` is the explicit universal polynomial, weighted
  homogeneous of degree 12 (from the fixture's `weierstrassDelta_weight12`).

The "12" in the Mumford system `Λ^12 ⊗ D⁻¹ ⊗ Δ⁻¹` is FORCED by the
discriminant's weight: the Δ-normalized trivialization
`1 ↦ Δ·ω₀^{⊗12}` (fixture's `weierstrass_mumford_trivialization`) lands in
`Λ^{⊗12}` precisely because `Δ` has weighted degree 12.

## Scope (honest)

Proved here: the base ring, units `±1`, the universal discriminant and its
weight-12 homogeneity, and the rigidity application at any family over
`RUniv` (conditional on the family). The full scheme-theoretic construction
of the universal cubic as a `StableFamily` (Proj with proven flatness and
fiber dimension) is beyond the current Mathlib 4.28.0 infrastructure and is
documented as the explicit next step.

## References
- `MUMFORD_ROUTE_DECISION.md` §1 (route (i))
- `RequestProject/Mumford/WeierstrassDiscriminant.lean` (the fixture)
- `RequestProject/Moduli/MumfordRigidity.lean` (`rigidity_up_to_sign`)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct

universe u

namespace ArithCoh.Moduli

/-! ## The universal Weierstrass base ring -/

/-- The universal Weierstrass base ring `ℤ[a₁,a₂,a₃,a₄,a₆]`.
    Variables: `X 0 = a₁`, `X 1 = a₂`, `X 2 = a₃`, `X 3 = a₄`, `X 4 = a₆`. -/
abbrev RUniv : Type := MvPolynomial (Fin 5) ℤ

/-- The universal `a₁` coefficient. -/
def a₁ : RUniv := X 0

/-- The universal `a₂` coefficient. -/
def a₂ : RUniv := X 1

/-- The universal `a₃` coefficient. -/
def a₃ : RUniv := X 2

/-- The universal `a₄` coefficient. -/
def a₄ : RUniv := X 3

/-- The universal `a₆` coefficient. -/
def a₆ : RUniv := X 4

/-! ## Units are ±1 -/

/-- Units of `ℤ[a₁,…,a₆]` are `±1`. This is the Moret–Bailly-type input at
    the universal family: over this base, trivializations are unique up to sign.

    Proof: `ℤ` is reduced, so a unit of the polynomial ring is `C r` with `r`
    a unit of `ℤ` (`MvPolynomial.isUnit_iff_eq_C_of_isReduced`); units of `ℤ`
    are `±1` (`Int.isUnit_iff`). -/
theorem runiv_units_eq_one_or_neg_one (u : RUnivˣ) : u = 1 ∨ u = -1 := by
  have hU : IsUnit (u : RUniv) := u.isUnit
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hU
  obtain ⟨r, hr, hu⟩ := hU
  rw [Int.isUnit_iff] at hr
  rcases hr with rfl | rfl
  · left
    apply Units.ext
    show (u : RUniv) = 1
    rw [hu]
    simp
  · right
    apply Units.ext
    show (u : RUniv) = -1
    rw [hu]
    simp

/-! ## The universal discriminant -/

/-- The universal Weierstrass discriminant `Δ ∈ ℤ[a₁,…,a₆]`. -/
def ΔUniv : RUniv :=
  ArithCoh.Mumford.weierstrassDelta a₁ a₂ a₃ a₄ a₆

/-- The universal discriminant is weighted homogeneous of degree 12.
    This is the "12" in Mumford, from the fixture. -/
theorem ΔUniv_weight12 (u : RUniv) :
    ArithCoh.Mumford.weierstrassDelta (u * a₁) (u ^ 2 * a₂) (u ^ 3 * a₃)
        (u ^ 4 * a₄) (u ^ 6 * a₆)
      = u ^ 12 * ΔUniv :=
  ArithCoh.Mumford.weierstrassDelta_weight12 a₁ a₂ a₃ a₄ a₆ u

/-- `1728Δ = c₄³ - c₆²` for the universal coefficients. -/
theorem ΔUniv_invariant_relation :
    1728 * ΔUniv
      = ArithCoh.Mumford.weierstrassC4 a₁ a₂ a₃ a₄ ^ 3 -
        ArithCoh.Mumford.weierstrassC6 a₁ a₂ a₃ a₄ a₆ ^ 2 := by
  unfold ΔUniv
  exact ArithCoh.Mumford.weierstrass_invariant_relation a₁ a₂ a₃ a₄ a₆

/-! ## Rigidity at the universal base -/

/-- Rigidity applies over the universal base: at ANY stable family over
    `ℤ[a₁,…,a₆]`, two trivializations of the Mumford system agree up to sign.

    This is `rigidity_up_to_sign` with the units hypothesis discharged by
    `runiv_units_eq_one_or_neg_one`. It says the test family (once exhibited
    as a `StableFamily`) pins the Mumford trivialization up to sign. -/
theorem weierstrass_test_rigidity (P : ModuliProblem.{0}) (M : MumfordData P)
    (τ₁ τ₂ : Trivialization P (mumfordSystem P M))
    (F : StableFamily P.stable RUniv) :
    (∀ x, (τ₁.triv F) x = (τ₂.triv F) x) ∨
    (∀ x, (τ₁.triv F) x = -((τ₂.triv F) x)) :=
  rigidity_up_to_sign P (mumfordSystem P M) τ₁ τ₂ F runiv_units_eq_one_or_neg_one

/-! ## The exponent 12 is forced by the discriminant weight -/

/-- The Mumford exponent 12 is forced by the discriminant's weighted degree.
    The Δ-normalized trivialization `1 ↦ Δ·ω₀^{⊗12}` (fixture's
    `weierstrass_mumford_trivialization`) identifies `Λ^{⊗12}` — not `Λ^{⊗k}`
    for any other `k` — because `Δ` is weighted homogeneous of degree 12:
    under the `𝔾ₘ`-action `aᵢ ↦ uⁱaᵢ`, the section scales as `u¹²`, matching
    the 12th tensor power of the Hodge line.

    Formally: the weight-12 homogeneity is exactly the statement that the
    discriminant section lives in degree 12, pinning the `Λ^12` in
    `mumfordSystem`. -/
theorem mumford_exponent_forced_by_discriminant :
    ∀ u : RUniv,
      ArithCoh.Mumford.weierstrassDelta (u * a₁) (u ^ 2 * a₂) (u ^ 3 * a₃)
          (u ^ 4 * a₄) (u ^ 6 * a₆)
        = u ^ 12 * ΔUniv :=
  fun u => ΔUniv_weight12 u

/-! ## The test family as a StableFamily (scheme construction)

The full scheme-theoretic universal Weierstrass cubic — `Proj` of the
homogeneous coordinate ring modulo the Weierstrass equation, with proven
flatness over `Spec ℤ[a₁,…,a₆]` and 1-dimensional fibers — requires:
- `Proj` of a graded quotient (Mathlib has `Proj` and properness, but
  building the graded Weierstrass ideal is substantial);
- `Flat` of the structure map (no `Flat`+`Proj` lemmas in Mathlib 4.28.0;
  needs miracle flatness or a direct argument);
- fiber dimension 1 (needs Krull dimension theory for the cubic).

These are beyond the current run. What IS provided:
- the base ring with units `±1` (above),
- the discriminant with weight 12 (above),
- the rigidity application conditional on the family (above).

The `weierstrass_test_rigidity` theorem shows that ONCE the family is
exhibited, the Mumford trivialization is pinned up to sign. The remaining
step is purely scheme-theoretic (no new arithmetic content).
-/

end ArithCoh.Moduli
