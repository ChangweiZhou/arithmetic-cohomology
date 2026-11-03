import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Clifford's product inequality on a function field (worker wF1, row Z15 `clifford`)

`F/K` a field extension, `v : AddValuation F (WithTop ℤ)` trivial on `K` (`hK`) with residue field `K`
(`hres`: two elements of equal value differ, up to a `K`-multiple, by one of larger value), i.e. the
valuation of a `K`-rational point of a curve with function field `F`. No other hypotheses.
* `frrVal_linearIndependent`: elements of pairwise distinct values are `K`-linearly independent;
* `frrValSet_card_le`, `frrValSet_finite`, `frrValSet_finrank_le`, `frrValSet_card_eq`: for `V`
  finite-dimensional, `#{v f : 0 ≠ f ∈ V} = dim V`;
* `frrVal_finrank_add_le_mul`: **`dim V + dim W ≤ dim (V·W) + 1`** for nonzero finite-dimensional `V, W`
  (Cauchy–Davenport `|A + B| ≥ |A| + |B| − 1` on the value sets in `ℤ`);
* `frrClifford_of_product`: Clifford's numerical step `2h⁰(D) ≤ deg D + 2` for `0 ≤ deg D ≤ 2g − 2` from
  Riemann–Roch-with-duality and `h⁰(D) + h⁰(K_X − D) ≤ g + 1`.
Applied to `V = H⁰(D)`, `W = H⁰(K_X − D)` (`V·W ⊆ H⁰(K_X)`) after a finite base change acquiring a
rational point, this is the `clifford` field of FRR's `FaltingsZetaGenericCurveFacts`; see
docs/FALTINGS_FRR_ROWS.md for what the adapter still needs on FRR's side.
-/

set_option autoImplicit false
noncomputable section
open scoped Pointwise

namespace ArithCoh.Deligne.FRR
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  (v : AddValuation F (WithTop ℤ))

/-- The values `{v f : 0 ≠ f ∈ V}` of a `K`-subspace, in `ℤ`. -/
def frrValSet (V : Submodule K F) : Set ℤ := {n | ∃ f ∈ V, f ≠ 0 ∧ v f = (n : WithTop ℤ)}

variable {v}

theorem frrVal_smul (hK : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 0) (c : K) (hc : c ≠ 0) (f : F) :
    v (c • f) = v f := by
  rw [Algebra.smul_def, v.map_mul, hK c hc, zero_add]

/-- Elements with pairwise distinct values are linearly independent. -/
theorem frrVal_linearIndependent (hK : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 0)
    (T : Finset ℤ) (g : T → F) (hg : ∀ t, v (g t) = ((t : ℤ) : WithTop ℤ)) :
    LinearIndependent K g := by
  rw [linearIndependent_iff']
  intro s c hsum i hi
  by_contra hci
  classical
  set s' := s.filter (fun j => c j ≠ 0)
  have hs' : s'.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  obtain ⟨i0, hi0, hmin⟩ := s'.exists_min_image (fun j => (j : ℤ)) hs'
  have hc0 : c i0 ≠ 0 := (Finset.mem_filter.mp hi0).2
  have hsum' : ∑ j ∈ s', c j • g j = 0 := by
    rw [Finset.sum_filter_of_ne (fun j _ h => by intro hc; rw [hc, zero_smul] at h; exact h rfl)]
    exact hsum
  rw [← Finset.add_sum_erase _ _ hi0] at hsum'
  have hrest : ((i0 : ℤ) : WithTop ℤ) < v (∑ j ∈ s'.erase i0, c j • g j) := by
    refine v.map_lt_sum (WithTop.coe_ne_top) (fun j hj => ?_)
    have hj' := Finset.mem_of_mem_erase hj
    have hcj : c j ≠ 0 := (Finset.mem_filter.mp hj').2
    rw [frrVal_smul hK _ hcj, hg]
    have hne : j ≠ i0 := Finset.ne_of_mem_erase hj
    have hle := hmin j hj'
    have hne' : (j : ℤ) ≠ (i0 : ℤ) := fun h => hne (Subtype.ext h)
    exact_mod_cast lt_of_le_of_ne hle (Ne.symm hne')
  have h1 : v (c i0 • g i0) = ((i0 : ℤ) : WithTop ℤ) := by rw [frrVal_smul hK _ hc0, hg]
  have h2 := v.map_add_eq_of_lt_left (x := c i0 • g i0) (h1 ▸ hrest)
  rw [hsum', v.map_zero, h1] at h2
  exact WithTop.top_ne_coe h2

/-- Choice of an element of each value. -/
theorem frrValSet_choose {V : Submodule K F} {n : ℤ} (h : n ∈ frrValSet v V) :
    ∃ f ∈ V, f ≠ 0 ∧ v f = (n : WithTop ℤ) := h

/-- Every finite set of values of `V` has at most `dim V` elements. -/
theorem frrValSet_card_le (hK : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 0)
    (V : Submodule K F) [Module.Finite K V] (T : Finset ℤ) (hT : (T : Set ℤ) ⊆ frrValSet v V) :
    T.card ≤ Module.finrank K V := by
  choose g hgV _ hgv using fun t : T => frrValSet_choose (hT t.2)
  have hli : LinearIndependent K (fun t : T => (⟨g t, hgV t⟩ : V)) := by
    apply LinearIndependent.of_comp V.subtype
    exact frrVal_linearIndependent hK T g hgv
  simpa using hli.fintype_card_le_finrank

theorem frrValSet_finite (hK : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 0)
    (V : Submodule K F) [Module.Finite K V] : (frrValSet v V).Finite := by
  by_contra hinf
  obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank K V + 1)
  have := frrValSet_card_le hK V T hT
  omega

/-- **Spanning**: one element of each value spans `V` (residue field `K`), so `dim V ≤ #values`. -/
theorem frrValSet_finrank_le (hK : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 0)
    (hres : ∀ f g : F, f ≠ 0 → g ≠ 0 → v f = v g → ∃ c : K, v f < v (f - c • g))
    (V : Submodule K F) [Module.Finite K V] :
    Module.finrank K V ≤ (frrValSet_finite hK V).toFinset.card := by
  classical
  set T := (frrValSet_finite hK V).toFinset
  have hT : ∀ t : T, (t : ℤ) ∈ frrValSet v V := fun t => (Set.Finite.mem_toFinset _).mp t.2
  choose g hgV hg0 hgv using fun t : T => frrValSet_choose (hT t)
  set N : F → ℕ := fun f => (T.filter (fun t => v f ≤ ((t : ℤ) : WithTop ℤ))).card
  have key : ∀ n, ∀ f ∈ V, N f = n → f ∈ Submodule.span K (Set.range g) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f hf hn
      by_cases hf0 : f = 0
      · rw [hf0]; exact Submodule.zero_mem _
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ((v.top_iff).not.mpr hf0)
      have hmT : m ∈ T := (Set.Finite.mem_toFinset _).mpr ⟨f, hf, hf0, hm.symm⟩
      obtain ⟨c, hc⟩ := hres f (g ⟨m, hmT⟩) hf0 (hg0 _) (by rw [hgv, hm])
      set f' := f - c • g ⟨m, hmT⟩
      have hf' : f' ∈ V := V.sub_mem hf (V.smul_mem c (hgV _))
      have hlt : N f' < N f := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨m, Finset.mem_filter.mpr ⟨hmT, hm.symm ▸ le_rfl⟩, fun h => ?_⟩
          have := (Finset.mem_filter.mp h).2
          rw [hm] at this
          exact (lt_irrefl _ (lt_of_lt_of_le hc this))
        · intro t ht
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, ?_⟩
          exact le_trans hc.le (Finset.mem_filter.mp ht).2
      have hmem := ih (N f') (hn ▸ hlt) f' hf' rfl
      have : f = f' + c • g ⟨m, hmT⟩ := by simp [f']
      rw [this]
      exact Submodule.add_mem _ hmem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  have hle : V ≤ Submodule.span K (Set.range g) := fun f hf => key _ f hf rfl
  have hspan : Submodule.span K (Set.range g) ≤ V := by
    rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩; exact hgV t
  have heq : Submodule.span K (Set.range g) = V := le_antisymm hspan hle
  have := finrank_range_le_card (R := K) g
  unfold Set.finrank at this
  rw [heq] at this
  simpa using this

/-- `dim V = #{v f : 0 ≠ f ∈ V}`. -/
theorem frrValSet_card_eq (hK : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 0)
    (hres : ∀ f g : F, f ≠ 0 → g ≠ 0 → v f = v g → ∃ c : K, v f < v (f - c • g))
    (V : Submodule K F) [Module.Finite K V] :
    (frrValSet_finite hK V).toFinset.card = Module.finrank K V :=
  le_antisymm (frrValSet_card_le hK V _ (by simp)) (frrValSet_finrank_le hK hres V)

theorem frrValSet_add_subset (V W : Submodule K F) :
    frrValSet v V + frrValSet v W ⊆ frrValSet v (V * W) := by
  rintro _ ⟨a, ⟨f, hf, hf0, hfa⟩, b, ⟨g, hg, hg0, hgb⟩, rfl⟩
  refine ⟨f * g, Submodule.mul_mem_mul hf hg, mul_ne_zero hf0 hg0, ?_⟩
  rw [v.map_mul, hfa, hgb]; rfl

theorem frrValSet_nonempty {V : Submodule K F} (hV : V ≠ ⊥) : (frrValSet v V).Nonempty := by
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ((v.top_iff).not.mpr hf0)
  exact ⟨m, f, hf, hf0, hm.symm⟩

/-- **The product inequality** `dim V + dim W ≤ dim (V·W) + 1` for nonzero finite-dimensional
`K`-subspaces of `F`, given a valuation `v` trivial on `K` with residue field `K`. -/
theorem frrVal_finrank_add_le_mul (hK : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 0)
    (hres : ∀ f g : F, f ≠ 0 → g ≠ 0 → v f = v g → ∃ c : K, v f < v (f - c • g))
    (V W : Submodule K F) (hVf : V.FG) (hWf : W.FG) (hV : V ≠ ⊥) (hW : W ≠ ⊥) :
    Module.finrank K V + Module.finrank K W ≤ Module.finrank K (V * W : Submodule K F) + 1 := by
  classical
  haveI : Module.Finite K V := Module.Finite.iff_fg.mpr hVf
  haveI : Module.Finite K W := Module.Finite.iff_fg.mpr hWf
  haveI : Module.Finite K (V * W : Submodule K F) := Module.Finite.iff_fg.mpr (Submodule.FG.mul hVf hWf)
  set TV := (frrValSet_finite hK V).toFinset
  set TW := (frrValSet_finite hK W).toFinset
  have hTV : TV.Nonempty := by
    obtain ⟨m, hm⟩ := frrValSet_nonempty (v := v) hV
    exact ⟨m, (Set.Finite.mem_toFinset _).mpr hm⟩
  have hTW : TW.Nonempty := by
    obtain ⟨m, hm⟩ := frrValSet_nonempty (v := v) hW
    exact ⟨m, (Set.Finite.mem_toFinset _).mpr hm⟩
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hTV hTW
  have hsub : ((TV + TW : Finset ℤ) : Set ℤ) ⊆ frrValSet v (V * W) := by
    rw [Finset.coe_add, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
    exact frrValSet_add_subset V W
  have h3 := frrValSet_card_le hK (V * W) _ hsub
  rw [frrValSet_card_eq hK hres V, frrValSet_card_eq hK hres W] at hcd
  omega

/-- **Clifford's inequality from the product inequality.** With `h⁰(D) − h⁰(K_X − D) = deg D + 1 − g`
(Riemann–Roch with Serre duality), and `h⁰(D) + h⁰(K_X − D) ≤ h⁰(K_X) + 1 = g + 1` whenever both are
positive (`frrVal_finrank_add_le_mul` applied to `V = H⁰(D)`, `W = H⁰(K_X − D)`, `V·W ⊆ H⁰(K_X)`),
for `0 ≤ deg D ≤ 2g − 2`: `2 h⁰(D) ≤ deg D + 2`. -/
theorem frrClifford_of_product (h0D h0KD g : ℕ) (deg : ℝ)
    (hRR : (h0D : ℝ) - h0KD = deg + 1 - g)
    (hmul : 0 < h0D → 0 < h0KD → h0D + h0KD ≤ g + 1)
    (hdeg0 : 0 ≤ deg) (hdeg : deg ≤ 2 * (g : ℝ) - 2) :
    2 * (h0D : ℝ) ≤ deg + 2 := by
  rcases Nat.eq_zero_or_pos h0D with h | h
  · rw [h]; push_cast; linarith
  rcases Nat.eq_zero_or_pos h0KD with h' | h'
  · rw [h'] at hRR; push_cast at hRR; linarith
  have := hmul h h'
  have hR : ((h0D + h0KD : ℕ) : ℝ) ≤ ((g + 1 : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at hR
  linarith

end ArithCoh.Deligne.FRR
