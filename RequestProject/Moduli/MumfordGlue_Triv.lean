module

public import RequestProject.Moduli.MumfordRigidity
public import Mathlib.RingTheory.PicardGroup

/-!
# Gluing trivializations: from Picard class to global trivialization

Lemma file 1/2 for the global Mumford comparison (auditor item 3).

- `linearEquivOfPicTrivial`: a trivial Picard class yields a linear equivalence
  with the base ring (via `CommRing.Pic.ext_iff` and `mk.linearEquiv`).
- `MumfordLocalTriviality`: per-family triviality of the Mumford system class.
- `glueMumfordTrivialization`: the local trivializations glue to a GLOBAL
  `Trivialization` of the Mumford system — the global Mumford isomorphism
  `λ(𝒪)^12 ≃ ⟨ω,ω⟩ ⊗ 𝒪(Δ)`.
- `globalMumford_canonical_up_to_sign`: feeding the glued trivialization into
  `MUM_glob_conditional`, any other trivialization agrees up to sign
  (rigidity kills the gluing ambiguity).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

universe u

namespace ArithCoh.Moduli.MumfordGlue

/-! ## From trivial Picard class to linear equivalence -/

/-- A trivial Picard class yields a linear equivalence with the base ring.
    This turns the class-level Mumford comparison (`= 1` in `Pic`) into the
    bundle-level trivialization that `Trivialization` packages. -/
noncomputable def linearEquivOfPicTrivial {R : Type u} [CommRing R]
    (p : CommRing.Pic R) (h : p = 1) : (p : Type u) ≃ₗ[R] R := by
  have e1 : (p : Type u) ≃ₗ[R] ((1 : CommRing.Pic R) : Type u) :=
    Classical.choice (CommRing.Pic.ext_iff.mp h)
  have e2 : ((1 : CommRing.Pic R) : Type u) ≃ₗ[R] R := by
    have hmk : (1 : CommRing.Pic R) = CommRing.Pic.mk R R :=
      CommRing.Pic.mk_self.symm
    rw [hmk]
    exact CommRing.Pic.mk.linearEquiv R R
  exact e1.trans e2

/-! ## Local triviality and gluing -/

/-- Per-family triviality of the Mumford system class: at every family, the
    Mumford system `Λ^12 ⊗ D⁻¹ ⊗ Δ⁻¹` has trivial Picard class. This is the
    "local Mumford isomorphism" data, packaged globally over the moduli
    problem. -/
structure MumfordLocalTriviality (P : ModuliProblem.{u}) (M : MumfordData P) where
  trivClass : ∀ {R : Type u} [CommRing R] (F : StableFamily P.stable R),
    (mumfordSystem P M).bundle F = 1

/-- **Gluing.** Per-family triviality of the Mumford system glues to a GLOBAL
    trivialization — the global Mumford isomorphism
    `λ(𝒪)^12 ≃ ⟨ω,ω⟩ ⊗ 𝒪(Δ)` over the moduli problem. -/
noncomputable def glueMumfordTrivialization (P : ModuliProblem.{u})
    (M : MumfordData P) (loc : MumfordLocalTriviality P M) :
    Trivialization P (mumfordSystem P M) where
  triv := fun {R} [CommRing R] F => linearEquivOfPicTrivial _ (loc.trivClass F)

/-- The glued global Mumford isomorphism is canonical up to sign: any other
    trivialization agrees with it up to sign (rigidity kills the gluing
    ambiguity). This feeds the glued trivialization into
    `MUM_glob_conditional` as its `τ_can` input. -/
theorem globalMumford_canonical_up_to_sign (P : ModuliProblem.{u})
    (M : MumfordData P) (loc : MumfordLocalTriviality P M)
    {R : Type u} [CommRing R] (F : StableFamily P.stable R)
    (hunits : ∀ u : Rˣ, u = 1 ∨ u = -1)
    (τ : Trivialization P (mumfordSystem P M)) :
    (∀ x, (τ.triv F) x = ((glueMumfordTrivialization P M loc).triv F) x) ∨
    (∀ x, (τ.triv F) x = -(((glueMumfordTrivialization P M loc).triv F) x)) :=
  MUM_glob_conditional P M (glueMumfordTrivialization P M loc) F hunits τ

end ArithCoh.Moduli.MumfordGlue
