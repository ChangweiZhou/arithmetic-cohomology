module

public import RequestProject.Jorgenson.Degeneration.SurfacePeriodLinearMaps
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Geometric holomorphic differential classes

Coordinate representatives may have arbitrary values outside chart targets.
Quotienting by representatives zero on every actual target removes those
irrelevant extensions. Actual chain periods descend to this geometric space,
so normalization proves independence of genuine one-forms.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Differentials

open ArithCoh.Jorgenson.Surface

universe u v
variable {M : Type u} [TopologicalSpace M]

def nullDifferentials (S : FiniteHolAtlas M) : Submodule ℂ (Differential S ℂ) where
  carrier := {ω | ∀ i z, z ∈ (S.chart i).target → coefficient ω i z = 0}
  zero_mem' := by intro i z hz; rfl
  add_mem' := by
    intro ω η hω hη i z hz
    rw [coefficient_add, hω i z hz, hη i z hz, add_zero]
  smul_mem' := by
    intro c ω hω i z hz
    change c * coefficient ω i z = 0
    rw [hω i z hz, mul_zero]

abbrev DifferentialClass (S : FiniteHolAtlas M) := (Differential S ℂ) ⧸ nullDifferentials S

def classOf (S : FiniteHolAtlas M) : Differential S ℂ →ₗ[ℂ] DifferentialClass S :=
  (nullDifferentials S).mkQ

theorem classOf_eq_iff {S : FiniteHolAtlas M} (ω η : Differential S ℂ) :
    classOf S ω = classOf S η ↔ ∀ i z, z ∈ (S.chart i).target → coefficient ω i z = coefficient η i z := by
  change (Submodule.Quotient.mk ω : DifferentialClass S) = Submodule.Quotient.mk η ↔ _
  rw [Submodule.Quotient.eq]
  constructor
  · intro h i z hz
    have he := h i z hz
    change coefficient ω i z - coefficient η i z = 0 at he
    exact sub_eq_zero.mp he
  · intro h i z hz
    change coefficient ω i z - coefficient η i z = 0
    exact sub_eq_zero.mpr (h i z hz)

theorem ChartChain.integral_null {S : FiniteHolAtlas M} {n : ℕ} (C : ChartChain S n)
    (ω : Differential S ℂ) (hω : ω ∈ nullDifferentials S) : C.integral ω = 0 := by
  unfold ChartChain.integral
  apply Finset.sum_eq_zero
  intro k hk
  unfold period
  calc
    (∫ t in (0 : ℝ)..1, deriv (C.curve k) t • coefficient ω (C.index k) (C.curve k t)) =
        ∫ _t in (0 : ℝ)..1, (0 : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [hω (C.index k) (C.curve k t) (C.mem k ht), smul_zero]
    _ = 0 := by simp

def ChartChain.classIntegral {S : FiniteHolAtlas M} {n : ℕ} (C : ChartChain S n) :
    DifferentialClass S →ₗ[ℂ] ℂ :=
  (nullDifferentials S).liftQ C.integralLinearMap (by
    intro ω hω
    exact C.integral_null ω hω)

@[simp] theorem ChartChain.classIntegral_classOf {S : FiniteHolAtlas M} {n : ℕ}
    (C : ChartChain S n) (ω : Differential S ℂ) : C.classIntegral (classOf S ω) = C.integral ω := rfl

theorem linearIndependent_classes_of_normalized {S : FiniteHolAtlas M}
    {J : Type v} [DecidableEq J] (m : J → ℕ) (A : ∀ j, ChartChain S (m j))
    (ω : J → Differential S ℂ)
    (hnorm : ∀ a j, (A a).integral (ω j) = if a = j then 1 else 0) :
    LinearIndependent ℂ (fun j => classOf S (ω j)) := by
  let P : DifferentialClass S →ₗ[ℂ] (J → ℂ) := LinearMap.pi (fun a => (A a).classIntegral)
  have himage : P ∘ (fun j => classOf S (ω j)) = fun j : J => Pi.single j (1 : ℂ) := by
    funext j a
    change (A a).classIntegral (classOf S (ω j)) = (Pi.single j (1 : ℂ) : J → ℂ) a
    rw [ChartChain.classIntegral_classOf, hnorm]
    by_cases h : a = j
    · subst a; simp
    · simp [h]
  apply LinearIndependent.of_comp P
  rw [himage]
  exact Pi.linearIndependent_single_one J ℂ

end ArithCoh.Jorgenson.Degeneration.Differentials
