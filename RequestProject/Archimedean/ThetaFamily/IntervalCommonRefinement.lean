module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.UnitInterval

/-!
# A common refinement of two finite unit-interval subdivisions

The finite union of the two sets of breakpoints is enumerated by its increasing
order isomorphism. Repeated breakpoints are allowed: their index maps may take
the same value. All three sequences are extended constantly after their last
index. This is the order-theoretic input to comparison of actual Abel path sums.
-/

@[expose] public noncomputable section

open scoped unitInterval

namespace ArithCoh.Archimedean.ThetaFamily

/-- Two finite monotone subdivisions of the unit interval have a constructed
common monotone refinement, together with monotone maps of their original
breakpoints into the refinement. Repeated breakpoints need no extra premise. -/
theorem intervalSubdivision_commonRefinement
    (t s : ℕ → unitInterval) (n m : ℕ)
    (ht : Monotone t) (hs : Monotone s)
    (ht0 : t 0 = 0) (hs0 : s 0 = 0)
    (htn : t n = 1) (hsm : s m = 1) :
    ∃ (k : ℕ) (u : ℕ → unitInterval) (f g : ℕ → ℕ),
      Monotone u ∧ u 0 = 0 ∧ u k = 1 ∧
      Monotone f ∧ Monotone g ∧ f 0 = 0 ∧ g 0 = 0 ∧
      f n = k ∧ g m = k ∧
      (∀ i, i ≤ n → u (f i) = t i) ∧
      (∀ j, j ≤ m → u (g j) = s j) := by
  classical
  let F : Finset unitInterval :=
    (Finset.range (n + 1)).image t ∪ (Finset.range (m + 1)).image s
  have htmem (i : ℕ) (hi : i ≤ n) : t i ∈ F := by
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  have hsmem (j : ℕ) (hj : j ≤ m) : s j ∈ F := by
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
  have hzero : (0 : unitInterval) ∈ F := by
    simpa only [ht0] using htmem 0 (Nat.zero_le n)
  have hone : (1 : unitInterval) ∈ F := by
    simpa only [htn] using htmem n le_rfl
  have hcard : 0 < F.card := Finset.card_pos.mpr ⟨0, hzero⟩
  let k := F.card - 1
  have hcard_eq : F.card = k + 1 := (Nat.sub_add_cancel hcard).symm
  let e : Fin (k + 1) ≃o ↥F := F.orderIsoOfFin hcard_eq
  have hezero : (e (0 : Fin (k + 1)) : unitInterval) = 0 := by
    have hle : e 0 ≤ ⟨0, hzero⟩ := by
      simpa only [e.apply_symm_apply] using
        e.monotone (show (0 : Fin (k + 1)) ≤ e.symm ⟨0, hzero⟩ from Nat.zero_le _)
    exact le_antisymm hle unitInterval.nonneg'
  have helast : (e (Fin.last k) : unitInterval) = 1 := by
    have hle : (⟨1, hone⟩ : ↥F) ≤ e (Fin.last k) := by
      simpa only [e.apply_symm_apply] using
        e.monotone (show e.symm ⟨1, hone⟩ ≤ Fin.last k from
          Nat.le_of_lt_succ (e.symm ⟨1, hone⟩).isLt)
    exact le_antisymm unitInterval.le_one' hle
  have hrzero : e.symm ⟨0, hzero⟩ = (0 : Fin (k + 1)) := by
    apply e.injective
    apply Subtype.ext
    simpa only [e.apply_symm_apply] using hezero.symm
  have hrlast : e.symm ⟨1, hone⟩ = Fin.last k := by
    apply e.injective
    apply Subtype.ext
    simpa only [e.apply_symm_apply] using helast.symm
  let u : ℕ → unitInterval := fun i =>
    (e ⟨min i k, Nat.lt_succ_of_le (Nat.min_le_right i k)⟩ : unitInterval)
  let T : ℕ → ↥F := fun i => ⟨t (min i n), htmem _ (Nat.min_le_right i n)⟩
  let S : ℕ → ↥F := fun j => ⟨s (min j m), hsmem _ (Nat.min_le_right j m)⟩
  let f : ℕ → ℕ := fun i => (e.symm (T i)).val
  let g : ℕ → ℕ := fun j => (e.symm (S j)).val
  have hu : Monotone u := by
    intro i j hij
    exact e.monotone (show
      (⟨min i k, Nat.lt_succ_of_le (Nat.min_le_right i k)⟩ : Fin (k + 1)) ≤
        ⟨min j k, Nat.lt_succ_of_le (Nat.min_le_right j k)⟩ from
      min_le_min_right k hij)
  have hf : Monotone f := by
    intro i j hij
    exact e.symm.monotone (show T i ≤ T j from ht (min_le_min_right n hij))
  have hg : Monotone g := by
    intro i j hij
    exact e.symm.monotone (show S i ≤ S j from hs (min_le_min_right m hij))
  have hu0 : u 0 = 0 := by
    simpa only [u, Nat.zero_min] using hezero
  have huk : u k = 1 := by
    simpa only [u, min_self, Fin.last] using helast
  have hT0 : T 0 = ⟨0, hzero⟩ := by
    apply Subtype.ext
    simp only [T, Nat.zero_min, ht0]
  have hS0 : S 0 = ⟨0, hzero⟩ := by
    apply Subtype.ext
    simp only [S, Nat.zero_min, hs0]
  have hTn : T n = ⟨1, hone⟩ := by
    apply Subtype.ext
    simp only [T, min_self, htn]
  have hSm : S m = ⟨1, hone⟩ := by
    apply Subtype.ext
    simp only [S, min_self, hsm]
  have hf0 : f 0 = 0 := by simp only [f, hT0, hrzero, Fin.val_zero]
  have hg0 : g 0 = 0 := by simp only [g, hS0, hrzero, Fin.val_zero]
  have hfn : f n = k := by simp only [f, hTn, hrlast, Fin.val_last]
  have hgm : g m = k := by simp only [g, hSm, hrlast, Fin.val_last]
  have hurank (x : ↥F) : u (e.symm x).val = (x : unitInterval) := by
    have hle : (e.symm x).val ≤ k := Nat.le_of_lt_succ (e.symm x).isLt
    have hidx : (⟨min (e.symm x).val k,
        Nat.lt_succ_of_le (Nat.min_le_right (e.symm x).val k)⟩ : Fin (k + 1)) =
        e.symm x := Fin.ext (min_eq_left hle)
    change (e ⟨min (e.symm x).val k, _⟩ : unitInterval) = (x : unitInterval)
    rw [hidx, e.apply_symm_apply]
  refine ⟨k, u, f, g, hu, hu0, huk, hf, hg, hf0, hg0, hfn, hgm, ?_, ?_⟩
  · intro i hi
    simpa only [f, T, min_eq_left hi] using hurank (T i)
  · intro j hj
    simpa only [g, S, min_eq_left hj] using hurank (S j)

end ArithCoh.Archimedean.ThetaFamily
