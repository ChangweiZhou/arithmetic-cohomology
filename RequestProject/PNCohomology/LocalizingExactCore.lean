module

public import RequestProject.PNCohomology.CechSystemConeCore
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Data.Fintype.Prod

/-! Original Cech exactness foundations retained on the actual cochains and sheaf restrictions.
Verification status is recorded in source-bound receipts under verification/.
No affine derived-cohomology, positive Cech comparison or finite-model conclusion is asserted here. -/

@[expose] public section
noncomputable section
namespace ArithCoh.CechSys.System

open Finset

universe u v w

variable {ι : Type u} [LinearOrder ι] [Fintype ι] {A : Type w} [CommRing A]
  (S : System.{u, v, w} ι A)

/-- **Čech exactness for localizing systems, in all degrees.** -/
theorem exactAt_of_localizing (f : ι → A) (hspan : Ideal.span (Set.range f) = ⊤)
    (hExt : ∀ (I : Finset ι) (k : ι) (x : S.M (insert k I)), ∃ (n : ℕ) (y : S.M I),
      S.ρ (subset_insert k I) y = f k ^ n • x)
    (hTors : ∀ (I : Finset ι) (k : ι) (y : S.M I), S.ρ (subset_insert k I) y = 0 →
      ∃ n : ℕ, f k ^ n • y = 0)
    (q : ℕ) : S.ExactAt q := by
  classical
  intro c hc hdc
  -- Step 1: extend the local primitives `cone k c` after multiplying by `f k ^ N`.
  choose n y hy using fun (k : ι) (I : Finset ι) => hExt I k (S.cone k c I)
  set N := Finset.univ.sup (fun p : ι × Finset ι => n p.1 p.2)
  have hnN : ∀ k I, n k I ≤ N := fun k I =>
    Finset.le_sup (f := fun p : ι × Finset ι => n p.1 p.2) (Finset.mem_univ (k, I))
  let Y : ι → S.Cochain := fun k I => if I.card = q then f k ^ (N - n k I) • y k I else 0
  have hYc : ∀ k, S.Conc q (Y k) := fun k I hI => by simp [Y, hI]
  have hY : ∀ k I, S.ρ (subset_insert k I) (Y k I) = f k ^ N • S.cone k c I := by
    intro k I
    by_cases hI : I.card = q
    · simp only [Y, hI, if_true, map_smul, hy, smul_smul, ← pow_add, Nat.sub_add_cancel (hnN k I)]
    · have h0 : S.cone k c I = 0 := by
        unfold cone
        split_ifs with hk
        · rfl
        · rw [hc (insert k I) (by rw [card_insert_of_notMem hk]; omega), smul_zero]
      simp [Y, hI, h0]
  -- Step 2: `d (Y k) - f k ^ N • c` restricts to zero on `D(f k)`.
  have hloc : ∀ k J, S.ρ (subset_insert k J) (S.d (Y k) J - f k ^ N • c J) = 0 := by
    intro k J
    have key := S.cone_identity k c J
    rw [hdc] at key
    have hz : S.cone k (0 : S.Cochain) J = 0 := S.cone_zero k J
    rw [hz, add_zero] at key
    have e : S.ρ (subset_insert k J) (S.d (Y k) J) = f k ^ N • S.ρ (subset_insert k J) (c J) := by
      rw [← key, d_apply, map_sum, smul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [map_zsmul, S.ρ_comp, ← S.ρ_comp (subset_insert k (J.erase i))
        (insert_subset_insert k (erase_subset i J)), hY, map_smul, smul_comm]
    rw [map_sub, e, map_smul, sub_self]
  -- Step 3: kill the torsion.
  choose m hm using fun (k : ι) (J : Finset ι) => hTors J k _ (hloc k J)
  set M := Finset.univ.sup (fun p : ι × Finset ι => m p.1 p.2)
  have hmM : ∀ k J, m k J ≤ M := fun k J =>
    Finset.le_sup (f := fun p : ι × Finset ι => m p.1 p.2) (Finset.mem_univ (k, J))
  let Z : ι → S.Cochain := fun k => f k ^ M • Y k
  have hZc : ∀ k, S.Conc q (Z k) := fun k => (hYc k).smul _
  have hZ : ∀ k, S.d (Z k) = f k ^ (N + M) • c := by
    intro k
    funext J
    have h1 : f k ^ M • (S.d (Y k) J - f k ^ N • c J) = 0 := by
      rw [← Nat.sub_add_cancel (hmM k J), pow_add, mul_smul, hm, smul_zero]
    rw [smul_sub, sub_eq_zero] at h1
    simp only [Z, map_smul, Pi.smul_apply]
    rw [h1, smul_smul, ← pow_add, add_comm M N]
  -- Step 4: partition of unity.
  obtain ⟨a, ha⟩ : ∃ a : ι → A, ∑ k, a k * f k ^ (N + M) = 1 := by
    have h := Ideal.span_pow_eq_top _ hspan (N + M)
    rw [← Set.range_comp] at h
    have h1 : (1 : A) ∈ Ideal.span (Set.range ((fun x => x ^ (N + M)) ∘ f)) := by
      rw [h]; trivial
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    exact ⟨a, ha⟩
  refine ⟨∑ k, a k • Z k, Conc.sum _ fun k _ => (hZc k).smul _, ?_⟩
  rw [map_sum]
  simp only [map_smul, hZ, smul_smul, ← Finset.sum_smul, ha, one_smul]

end ArithCoh.CechSys.System
