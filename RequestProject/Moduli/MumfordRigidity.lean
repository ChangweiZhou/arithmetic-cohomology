module

public import RequestProject.Moduli.ModuliProblem
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Moduli rigidity and the Mumford isomorphism (route (i))

This file proves the rigidity machine: given
- a moduli problem `P` of stable curves,
- Mumford data (Hodge `Λ`, Deligne pairing `D`, discriminant `Δ` as line
  bundle systems), and
- a trivialization `τ_can` of the Mumford system
  `M := Λ^12 ⊗ D⁻¹ ⊗ Δ⁻¹` (the GRR input),

any two trivializations differ by a unit at each family; if the only units are
`±1` (Moret–Bailly), the trivialization is canonical up to sign. This is the
integral Mumford normalization `MUM-glob`, conditional on the geometric inputs.

## References
- `MUMFORD_ROUTE_DECISION.md` §1
- `RequestProject/DRR/HorizontalIteration/AbsoluteReduction.lean` (`hmum`)
- `RequestProject/Mumford/GlobalMumford.lean` (`mumford_generic_section_descent`)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

namespace ArithCoh.Moduli

/-! ## Trivializations -/

/-- A trivialization of a line bundle system: for every family, a trivialization
    of the underlying invertible module. This is the functorial shadow of a
    nowhere-vanishing section of a line bundle on the moduli stack. The base-change
    compatibility is a separate property (to be added). -/
structure Trivialization (P : ModuliProblem.{u}) (L : LineBundleSystem P) where
  triv : ∀ {R : Type u} [CommRing R] (F : StableFamily P.stable R),
    ((L.bundle F : Type u) ≃ₗ[R] R)

/-! ## The rigidity theorem (pointwise) -/

/-- An `R`-linear automorphism of `R` is multiplication by a unit. -/
def unitOfLinearEquivSelf {R : Type u} [CommRing R] (e : R ≃ₗ[R] R) : Rˣ :=
  have key : ∀ x : R, e x = x * e 1 := fun x => by
    have h1 : e x = x • e 1 := by
      calc e x = e (x • (1 : R)) := by congr 1; rw [smul_eq_mul, mul_one]
        _ = x • e 1 := map_smul e x 1
    rw [h1, smul_eq_mul]
  have h2 : (e.symm 1) * (e 1) = 1 := by
    have := key (e.symm 1)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
  Units.mk (e 1) (e.symm 1)
    (by rw [mul_comm]; exact h2)
    h2

/-- The ratio of two trivializations at a family is a unit. -/
def ratioUnitAt (P : ModuliProblem.{u}) (L : LineBundleSystem P)
    (τ₁ τ₂ : Trivialization P L)
    {R : Type u} [CommRing R] (F : StableFamily P.stable R) : Rˣ :=
  unitOfLinearEquivSelf ((τ₂.triv F).symm.trans (τ₁.triv F))

/-- Two trivializations differ by the ratio unit: `τ₁ = u • τ₂`. -/
theorem ratioUnitAt_spec (P : ModuliProblem.{u}) (L : LineBundleSystem P)
    (τ₁ τ₂ : Trivialization P L)
    {R : Type u} [CommRing R] (F : StableFamily P.stable R) :
    ∀ x, (τ₁.triv F) x = (ratioUnitAt P L τ₁ τ₂ F : R) * (τ₂.triv F) x := by
  intro x
  -- Let `e = (τ₂.triv F).symm.trans (τ₁.triv F) : R ≃ₗ[R] R`.
  -- Then `(u : R) = e 1`, and `(τ₁.triv F) x = e ((τ₂.triv F) x)`.
  -- By linearity, `e z = z * e 1`, so `(τ₁.triv F) x = ((τ₂.triv F) x) * u`.
  have key : ∀ z : R, ((τ₂.triv F).symm.trans (τ₁.triv F)) z
      = z * (((τ₂.triv F).symm.trans (τ₁.triv F)) 1) := by
    intro z
    have h1 : ((τ₂.triv F).symm.trans (τ₁.triv F)) z
        = z • (((τ₂.triv F).symm.trans (τ₁.triv F)) 1) := by
      calc ((τ₂.triv F).symm.trans (τ₁.triv F)) z
          = ((τ₂.triv F).symm.trans (τ₁.triv F)) (z • (1 : R)) := by
            congr 1; rw [smul_eq_mul, mul_one]
        _ = z • (((τ₂.triv F).symm.trans (τ₁.triv F)) 1) :=
          map_smul _ z 1
    rw [h1, smul_eq_mul]
  have h2 : (τ₁.triv F) x
      = ((τ₂.triv F).symm.trans (τ₁.triv F)) ((τ₂.triv F) x) := by
    simp [LinearEquiv.trans_apply]
  have h3 : ((ratioUnitAt P L τ₁ τ₂ F : Rˣ) : R)
      = (((τ₂.triv F).symm.trans (τ₁.triv F)) 1) := rfl
  rw [h2, key, h3, mul_comm]

/-! ## Mumford data -/

/-- The Mumford data: the Hodge bundle `Λ`, the Deligne pairing `D`, and the
    discriminant `Δ`, as line bundle systems on the moduli problem.
    Their geometric constructions (determinant of cohomology, Deligne pairing,
    discriminant section) are later phases; here they are named data. -/
structure MumfordData (P : ModuliProblem.{u}) where
  hodge : LineBundleSystem P
  deligne : LineBundleSystem P
  discriminant : LineBundleSystem P

/-- The Mumford system `M := Λ^12 ⊗ D⁻¹ ⊗ Δ⁻¹` as a line bundle system.
    We construct it via `CommRing.Pic` arithmetic. -/
noncomputable def mumfordSystem (P : ModuliProblem.{u}) (M : MumfordData P) :
    LineBundleSystem P where
  bundle := fun {R} [CommRing R] (F : StableFamily P.stable R) =>
    (M.hodge.bundle F)^12 * (M.deligne.bundle F)⁻¹ * (M.discriminant.bundle F)⁻¹

/-! ## The Mumford isomorphism (conditional) -/

/-- Rigidity: if the only units are `±1`, two trivializations agree up to sign
    at each family. This is the Moret–Bailly rigidity step. -/
theorem rigidity_up_to_sign (P : ModuliProblem.{u}) (L : LineBundleSystem P)
    (τ₁ τ₂ : Trivialization P L)
    {R : Type u} [CommRing R] (F : StableFamily P.stable R)
    (hunits : ∀ u : Rˣ, u = 1 ∨ u = -1) :
    (∀ x, (τ₁.triv F) x = (τ₂.triv F) x) ∨ (∀ x, (τ₁.triv F) x = -((τ₂.triv F) x)) := by
  obtain hu := hunits (ratioUnitAt P L τ₁ τ₂ F)
  rcases hu with h1 | hneg
  · left
    intro x
    have hspec := ratioUnitAt_spec P L τ₁ τ₂ F x
    have hval : ((ratioUnitAt P L τ₁ τ₂ F : Rˣ) : R) = 1 := by
      rw [h1]
      rfl
    rw [hspec, hval, one_mul]
  · right
    intro x
    have hspec := ratioUnitAt_spec P L τ₁ τ₂ F x
    have hval : ((ratioUnitAt P L τ₁ τ₂ F : Rˣ) : R) = -1 := by
      rw [hneg]
      simp
    rw [hspec, hval, neg_one_mul]

/-- The integral Mumford normalization, conditional on the geometric inputs:
    given Mumford data and a trivialization `τ_can` of the Mumford system
    (the GRR input), plus the Moret–Bailly units hypothesis, the Mumford system
    is canonically trivial up to sign. This is `MUM-glob`. -/
theorem MUM_glob_conditional (P : ModuliProblem.{u}) (M : MumfordData P)
    (τ_can : Trivialization P (mumfordSystem P M))
    {R : Type u} [CommRing R] (F : StableFamily P.stable R)
    (hunits : ∀ u : Rˣ, u = 1 ∨ u = -1)
    (τ : Trivialization P (mumfordSystem P M)) :
    (∀ x, (τ.triv F) x = (τ_can.triv F) x) ∨
    (∀ x, (τ.triv F) x = -((τ_can.triv F) x)) :=
  rigidity_up_to_sign P (mumfordSystem P M) τ τ_can F hunits

end ArithCoh.Moduli
