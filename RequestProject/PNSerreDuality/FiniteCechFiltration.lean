module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.Nat.Init

/-!
# Finite Čech-filtration cycle correction

This is the finite induction used for the augmentation cone. If a cycle in level `p`
can be corrected by a boundary into level `p + 1`, and level `N + 1` is zero, every
cycle in level zero is a boundary. No splitting of the row maps is required.

The concrete filtration and its one-step correction must be supplied separately;
this lemma alone does not assert that the S3B augmentation is a quasi-isomorphism.
-/

@[expose] public section

open CategoryTheory

namespace ArithCoh.PNSerre

universe u v

variable {R : Type u} [Ring R]

/-- A finite cycle-correction argument proves acyclicity. The only filtration
properties used are its exhaustive first level, its zero last level, and the
ability to move a cycle to the next level by subtracting a boundary. -/
theorem acyclic_of_finite_cech_filtration
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (N : ℕ)
    (levels : ℕ → (k : ℤ) → Submodule R (K.X k))
    (htop : ∀ k, levels 0 k = ⊤)
    (hbot : ∀ k, levels (N + 1) k = ⊥)
    (hstep : ∀ p, p ≤ N → ∀ (k : ℤ) (x : K.X k),
      x ∈ levels p k → (K.d k (k + 1)).hom x = 0 →
      ∃ y : K.X (k - 1), x - (K.d (k - 1) k).hom y ∈ levels (p + 1) k) :
    K.Acyclic := by
  have hboundary (p : ℕ) (hp : p ≤ N + 1) :
      ∀ (k : ℤ) (x : K.X k), x ∈ levels p k →
        (K.d k (k + 1)).hom x = 0 →
        ∃ y : K.X (k - 1), (K.d (k - 1) k).hom y = x := by
    induction hp using Nat.decreasingInduction with
    | self =>
        intro k x hx _
        have hx0 : x = 0 := by
          simpa only [hbot k, Submodule.mem_bot] using hx
        exact ⟨0, by rw [map_zero, hx0]⟩
    | of_succ p hp ih =>
        intro k x hx hcycle
        obtain ⟨y, hy⟩ := hstep p (Nat.le_of_lt_succ hp) k x hx hcycle
        have hdd : (K.d k (k + 1)).hom ((K.d (k - 1) k).hom y) = 0 := by
          have h := congrArg (fun f => f.hom y) (K.d_comp_d (k - 1) k (k + 1))
          simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
            ModuleCat.hom_zero, LinearMap.zero_apply] using h
        have hcycle' :
            (K.d k (k + 1)).hom (x - (K.d (k - 1) k).hom y) = 0 := by
          rw [map_sub, hcycle, hdd, sub_self]
        obtain ⟨z, hz⟩ := ih k (x - (K.d (k - 1) k).hom y) hy hcycle'
        refine ⟨z + y, ?_⟩
        rw [map_add, hz, sub_add_cancel]
  intro k
  rw [K.exactAt_iff' (k - 1) k (k + 1) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro x hx
  exact hboundary 0 (Nat.zero_le _) k x (by simp only [htop k, Submodule.mem_top]) hx

end ArithCoh.PNSerre
