module

public import RequestProject.PNCohomology.CechSystemCore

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

/-- **Exactness of the Čech complex in Čech degree `q`** (cardinality `q + 1`). -/
def ExactAt (q : ℕ) : Prop :=
  ∀ c : S.Cochain, S.Conc (q + 1) c → S.d c = 0 → ∃ b : S.Cochain, S.Conc q b ∧ S.d b = c


/-! ### Support in a subset of the index type -/

/-- `c` is supported on the subsets of `T`. -/
def Supp (T : Finset ι) (c : S.Cochain) : Prop := ∀ I : Finset ι, ¬ I ⊆ T → c I = 0

/-- **The differential at `J ∪ {a}` for `a` larger than every element of `J`.** -/
theorem d_insert_max (c : S.Cochain) {a : ι} {J : Finset ι} (haJ : ∀ x ∈ J, x < a) :
    S.d c (insert a J) = (-1 : ℤ) ^ J.card • S.ρ (subset_insert a J) (c J) +
      ∑ i ∈ J, sgn i (J.erase i) •
        S.ρ (insert_subset_insert a (erase_subset i J)) (c (insert a (J.erase i))) := by
  have ha : a ∉ J := fun h => lt_irrefl a (haJ a h)
  rw [d_apply, sum_insert ha]
  congr 1
  · rw [ρ_congr (S := S) (erase_insert ha) _ (subset_insert a J) c, erase_insert ha]
    congr 1
    unfold sgn
    rw [filter_true_of_mem haJ]
  · refine sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    have he : (insert a J).erase i = insert a (J.erase i) := erase_insert_of_ne (Ne.symm hia)
    rw [ρ_congr (S := S) he _ (insert_subset_insert a (erase_subset i J)) c, he,
      sgn_insert_of_gt _ (haJ i hi)]

end ArithCoh.CechSys.System
