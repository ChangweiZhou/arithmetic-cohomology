module

public import RequestProject.Arith.TwoTermQuasiIsoCore
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs

/-! The original finite-projective model record and full cohomology equivalences. -/

@[expose] public section
noncomputable section

universe u

open TensorProduct

namespace ArithCoh

variable {R : Type u} [CommRing R] {C0 C1 : Type u} [AddCommGroup C0] [AddCommGroup C1]
  [Module R C0] [Module R C1]

variable (R) in
/-- A **finite projective model** of the `R`-linear two-term complex `δ : C⁰ → C¹`: a two-term
complex `d : P⁰ → P¹` of finitely generated projective `R`-modules with an `R`-linear
quasi-isomorphism `P → C`. -/
structure FiniteProjectiveModel (δ : C0 →ₗ[R] C1) where
  /-- Degree-zero term. -/
  P0 : Type u
  /-- Degree-one term. -/
  P1 : Type u
  [acg0 : AddCommGroup P0]
  [acg1 : AddCommGroup P1]
  [mod0 : Module R P0]
  [mod1 : Module R P1]
  [proj0 : Module.Projective R P0]
  [fin0 : Module.Finite R P0]
  [proj1 : Module.Projective R P1]
  [fin1 : Module.Finite R P1]
  /-- The differential. -/
  d : P0 →ₗ[R] P1
  /-- The comparison chain map to `C`. -/
  toC : TwoTermHom d δ
  /-- The comparison is a quasi-isomorphism. -/
  quasiIso : IsQuasiIso toC

attribute [instance] FiniteProjectiveModel.acg0 FiniteProjectiveModel.acg1
  FiniteProjectiveModel.mod0 FiniteProjectiveModel.mod1 FiniteProjectiveModel.proj0
  FiniteProjectiveModel.fin0 FiniteProjectiveModel.proj1 FiniteProjectiveModel.fin1

namespace FiniteProjectiveModel

variable {δ : C0 →ₗ[R] C1} (M : FiniteProjectiveModel R δ)

/-- `ker(P⁰ → P¹) ≃ₗ[R] H⁰(C)`. -/
def H0_equiv : TwoTermH0 M.d ≃ₗ[R] TwoTermH0 δ := LinearEquiv.ofBijective M.toC.H0map M.quasiIso.1

/-- `coker(P⁰ → P¹) ≃ₗ[R] H¹(C)`, torsion included. -/
def H1_equiv : TwoTermH1 M.d ≃ₗ[R] TwoTermH1 δ := LinearEquiv.ofBijective M.toC.H1map M.quasiIso.2

end FiniteProjectiveModel

end ArithCoh
