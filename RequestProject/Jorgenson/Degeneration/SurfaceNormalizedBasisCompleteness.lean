module

public import RequestProject.Jorgenson.Degeneration.SurfaceDifferentialClasses
public import Mathlib.LinearAlgebra.Basis.Basic

/-! # Actual normalized covectors form a basis when periods separate classes

Completeness is deduced from zero-period uniqueness, rather than supplied as
an assumption about a varying normalized family. The expansion and basis live
in geometric differential classes, with irrelevant off-chart values removed.
-/

@[expose] public noncomputable section

open Set Module

namespace ArithCoh.Jorgenson.Degeneration.Differentials

open ArithCoh.Jorgenson.Surface

universe u v
variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {J : Type v} [Fintype J] [DecidableEq J]
variable (m : J → ℕ) (A : ∀ j, ChartChain S (m j)) (ω : J → Differential S ℂ)
variable (hnorm : ∀ a j, (A a).integral (ω j) = if a = j then 1 else 0)
variable (hsep : ∀ η : Differential S ℂ, (∀ a, (A a).integral η = 0) → classOf S η = 0)

include hnorm hsep

theorem normalized_class_expansion (η : Differential S ℂ) :
    classOf S η = ∑ j, (A j).integral η • classOf S (ω j) := by
  let σ : Differential S ℂ := ∑ j, (A j).integral η • ω j
  have hσ (a : J) : (A a).integral σ = (A a).integral η := by
    change (A a).integralLinearMap (∑ j, (A j).integral η • ω j) = _
    rw [map_sum]
    simp_rw [map_smul]
    change (∑ j, (A j).integral η * (A a).integral (ω j)) = _
    simp only [hnorm, mul_ite, mul_one, mul_zero]
    simp
  have hzero : ∀ a, (A a).integral (η - σ) = 0 := by
    intro a
    change (A a).integralLinearMap (η - σ) = 0
    rw [map_sub]
    change (A a).integral η - (A a).integral σ = 0
    rw [hσ, sub_self]
  have h := hsep (η - σ) hzero
  rw [map_sub] at h
  have he := sub_eq_zero.mp h
  simpa only [σ, map_sum, map_smul] using he

theorem normalized_classes_span :
    Submodule.span ℂ (Set.range (fun j => classOf S (ω j))) = ⊤ := by
  apply top_unique
  intro x hx
  refine Submodule.Quotient.induction_on (nullDifferentials S) x ?_
  intro η
  change classOf S η ∈ Submodule.span ℂ (Set.range (fun j => classOf S (ω j)))
  rw [normalized_class_expansion m A ω hnorm hsep η]
  apply Submodule.sum_mem
  intro j hj
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

def normalizedGeometricBasis : Basis J ℂ (DifferentialClass S) :=
  Basis.mk (linearIndependent_classes_of_normalized m A ω hnorm)
    (by rw [normalized_classes_span m A ω hnorm hsep])

theorem normalizedGeometricBasis_apply (j : J) :
    normalizedGeometricBasis m A ω hnorm hsep j = classOf S (ω j) :=
  Basis.mk_apply _ _ j

end ArithCoh.Jorgenson.Degeneration.Differentials
