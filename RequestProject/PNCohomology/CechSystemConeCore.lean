module

public import RequestProject.PNCohomology.CechSystemExactnessCore

/-! Original Cech exactness foundations retained on the actual cochains and sheaf restrictions.
Verification status is recorded in source-bound receipts under verification/.
No affine derived-cohomology, positive Cech comparison or finite-model conclusion is asserted here. -/

@[expose] public section
noncomputable section
open Finset
universe u v w
namespace ArithCoh.CechSys.System
variable {ι : Type u} [LinearOrder ι] {R : Type w} [CommRing R]
  (S : System.{u,v,w} ι R)

/-- The "insert `k`" contraction: `(cone k c) I = sgn k I • c (I ∪ {k})` if `k ∉ I`, else `0`.
It takes values in the shifted system `I ↦ M (insert k I)`. -/
def cone (k : ι) (c : S.Cochain) (I : Finset ι) : S.M (insert k I) :=
  if k ∈ I then 0 else sgn k I • c (insert k I)

lemma cone_add (k : ι) (c c' : S.Cochain) (I : Finset ι) :
    S.cone k (c + c') I = S.cone k c I + S.cone k c' I := by
  unfold cone; split_ifs <;> simp [smul_add]

lemma cone_smul (k : ι) (r : R) (c : S.Cochain) (I : Finset ι) :
    S.cone k (r • c) I = r • S.cone k c I := by
  unfold cone; split_ifs
  · simp
  · rw [Pi.smul_apply, smul_comm]

lemma cone_zero (k : ι) (I : Finset ι) : S.cone k 0 I = 0 := by
  unfold cone; split_ifs <;> simp

/-- **The cone identity.**  For every cochain `c`, every `k` and every `J`,
`∑_{i ∈ J} sgn i (J∖i) • ρ ((cone k c)(J∖i)) + (cone k (d c)) J = ρ (c J)` in `M (J ∪ {k})`.
In particular `cone k` is a contracting homotopy wherever `M (I ∪ {k}) = M I`. -/
theorem cone_identity (k : ι) (c : S.Cochain) (J : Finset ι) :
    ∑ i ∈ J, sgn i (J.erase i) •
        S.ρ (insert_subset_insert k (erase_subset i J)) (S.cone k c (J.erase i)) +
      S.cone k (S.d c) J = S.ρ (subset_insert k J) (c J) := by
  classical
  by_cases hk : k ∈ J
  · have h0 : S.cone k (S.d c) J = 0 := by simp [cone, hk]
    rw [h0, add_zero, sum_eq_single k]
    · simp only [cone, notMem_erase, if_false, map_zsmul, smul_smul, sgn_mul_self, one_smul]
      exact ρ_congr (S := S) (insert_erase hk) _ _ c
    · intro i _ hik
      have : k ∈ J.erase i := mem_erase.2 ⟨Ne.symm hik, hk⟩
      simp [cone, this]
    · intro h; exact absurd hk h
  · have hc : S.cone k (S.d c) J = sgn k J • S.d c (insert k J) := by simp [cone, hk]
    rw [hc, d_apply, sum_insert hk, smul_add, smul_smul]
    rw [ρ_congr (S := S) (erase_insert hk) (erase_subset k (insert k J)) (subset_insert k J) c]
    rw [erase_insert hk, sgn_mul_self, one_smul]
    rw [← add_assoc, add_right_comm, add_eq_right, smul_sum, ← sum_add_distrib]
    refine sum_eq_zero fun i hi => ?_
    have hki : k ∉ J.erase i := fun h => hk (mem_of_mem_erase h)
    have hik : i ≠ k := fun h => hk (h ▸ hi)
    have he : (insert k J).erase i = insert k (J.erase i) := by
      rw [erase_insert_of_ne (Ne.symm hik)]
    simp only [cone, hki, if_false, map_zsmul, smul_smul]
    rw [ρ_congr (S := S) he (erase_subset i (insert k J))
      (insert_subset_insert k (erase_subset i J)) c, ← add_smul]
    convert zero_smul ℤ _ using 2
    have hiI : i ∉ J.erase i := notMem_erase i J
    have hJ : J = insert i (J.erase i) := (insert_erase hi).symm
    have hs := sgn_swap' (I := J.erase i) hik hiI hki
    have hsk : sgn k J = sgn k (insert i (J.erase i)) := by rw [← hJ]
    rw [hsk, he, hs]
    ring

end ArithCoh.CechSys.System
