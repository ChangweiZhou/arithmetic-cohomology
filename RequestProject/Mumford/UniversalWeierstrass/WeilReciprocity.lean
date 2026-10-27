import RequestProject.Mumford.UniversalWeierstrass.DivisorNorm
import RequestProject.Infrastructure.BlockSwapSign

/-!
# Weil reciprocity on the Weierstrass family

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §23 and the committed receipt.

For `f`, `g ∈ O(D₊Z)` with monic polar parts of orders `w`, `w'` at `O`
(`div f = V(f) − w·O`, `div g = V(g) − w'·O`):

  **`weil_reciprocity`**: `Nm_{V(f)}(g) = (−1)^{w w'} · Nm_{V(g)}(f)`.

This is `f(div g) = g(div f)` in the norm convention. The contribution of `O` is the tame symbol
`(−1)^{w w'}`, because the leading coefficients are one. No disjointness is needed: both sides
vanish together.

**Proof.** In `Q = O/(fg)` (free of rank `w + w'`) consider the family
`v = (g·m_i)_{i < w} ⊔ (f·m'_j)_{j < w'}`, the image of the bases of `O/(f) ⊕ O/(g)` under
`(a, b) ↦ g a + f b`.
* In the basis `U₁ = (m_i) ⊔ (f·m'_j)` adapted to `0 → O/(g) --f--> Q → O/(f) → 0`, the matrix of
  `v` is block triangular, with diagonal blocks `g·` on `O/(f)` and the identity. So
  `U₁.det v = Nm_{V(f)}(g)` (`basisU_det_vFam`).
* Symmetrically, the basis `U₂` adapted to the other sequence gives `Nm_{V(g)}(f)`.
* `U₁` and `U₂` are both unitriangular, up to a permutation, in the standard monomial basis of
  `Q`, ordered by pole order (`det_uFam`). Their quotient is the sign of a permutation, which is
  a block swap conjugated by two transpositions. Its sign is `(−1)^{w w'}`
  (`Infrastructure/BlockSwapSign.lean`).
-/

noncomputable section

open Equiv

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] {W : WeierstrassCurve k}

/-! ### Pole orders of the standard monomials -/

lemma sw_lt_iff {N : ℕ} {p q : Fin N} : sw N p < sw N q ↔ p < q := by
  have := p.isLt; have := q.isLt
  rw [Fin.lt_def]; unfold sw; split_ifs <;> omega

lemma sw_inj {N : ℕ} {p q : Fin N} (h : sw N p = sw N q) : p = q := sw_injective N h

/-! ### A refined decomposition -/

variable {f : ZRing W} {w : ℕ}

/-- `decompF` with the vanishing of the coefficients above the pole order. -/
theorem decompF_le (hf : MonicPolar f w) (N : ℤ) (g : ZRing W) (hg : resZ W g ∈ Fil W N) :
    ∃ (c : Fin w → k) (u : ZRing W), g = linMonW W w c + f * u ∧
      ∀ j, N < (sw w j : ℤ) → c j = 0 := by
  suffices key : ∀ n : ℕ, ∀ g : ZRing W, resZ W g ∈ Fil W ((n : ℤ) - 1) →
      ∃ (c : Fin w → k) (u : ZRing W), g = linMonW W w c + f * u ∧
        ∀ j, (n : ℤ) - 1 < (sw w j : ℤ) → c j = 0 by
    obtain ⟨c, u, h1, h2⟩ := key (N + 1).toNat g (Fil_mono W (by omega) hg)
    exact ⟨c, u, h1, fun j hj => h2 j (by omega)⟩
  intro n
  induction n with
  | zero =>
    intro g hg
    have : g = 0 := by
      apply resZ_injective W
      rw [map_zero]
      refine (ovBasis W).repr.injective (Finsupp.ext fun q => ?_)
      rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      have h1 := zSupport W hne
      have h2 := mem_Fil.mp hg q (by obtain ⟨m, i⟩ := q; have := i.isLt; simp [wt] at h1 ⊢; omega)
      exact hne h2
    exact ⟨0, 0, by simp [this], fun _ _ => rfl⟩
  | succ n ih =>
    intro g hg
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring] at hg
    set c₀ := lc W n (resZ W g)
    by_cases hq : (wtIdx (n : ℤ)).1 < 0
    · have h0 : c₀ = 0 := by
        by_contra hne
        exact absurd (zSupport W hne) (by omega)
      obtain ⟨c, u, h1, h2⟩ := ih g (mem_Fil_pred hg h0)
      exact ⟨c, u, h1, fun j hj => h2 j (by push_cast at hj ⊢; omega)⟩
    push_neg at hq
    have hn1 : n ≠ 1 := by
      have := wt_ne_one_of_nonneg hq; rw [wt_wtIdx] at this; exact_mod_cast this
    by_cases hS : (n < w ∧ n ≠ 1) ∨ n = w + 1
    · obtain ⟨j, hj⟩ := sw_surj hf.two_le hS
      obtain ⟨c, u, hcu, hc⟩ := ih (g - c₀ • zmon W (sw w j)) (by
        refine mem_Fil_pred ?_ ?_
        · rw [map_sub, map_smul, hj]
          exact sub_mem hg (Submodule.smul_mem _ _ (zmon_Fil W hn1))
        · rw [map_sub, map_smul, hj, map_sub, map_smul, lc_zmon W hn1, smul_eq_mul, mul_one,
            sub_self])
      refine ⟨c + Pi.single j c₀, u, ?_, ?_⟩
      · have hs : linMonW W w (Pi.single j c₀) = c₀ • zmon W (sw w j) := by
          rw [linMonW_apply]; simp [Pi.single_apply]
        rw [map_add, hs]
        rw [sub_eq_iff_eq_add] at hcu
        rw [hcu]; abel
      · intro j' hj'
        have hne : j' ≠ j := by rintro rfl; push_cast at hj'; omega
        rw [Pi.add_apply, hc j' (by push_cast at hj' ⊢; omega), Pi.single_eq_of_ne hne, add_zero]
    · have hw : w ≤ n ∧ n ≠ w + 1 := by push_neg at hS; omega
      have hm1 : n - w ≠ 1 := by omega
      set z := zmon W (n - w)
      have hfz : resZ W (f * z) ∈ Fil W n ∧ lc W n (resZ W (f * z)) = 1 := by
        rw [map_mul]
        have hb := zmon_Fil W hm1
        have hm := mul_mem_Fil hf.mem hb
        have hl := lc_mul hf.mem hb
        rw [show ((w : ℤ) + ((n - w : ℕ) : ℤ)) = n by push_cast [hw.1]; ring] at hm hl
        refine ⟨hm, ?_⟩
        rw [hl, hf.lc_one, one_mul, lc_zmon W hm1]
      obtain ⟨c, u, hcu, hc⟩ := ih (g - c₀ • (f * z)) (by
        refine mem_Fil_pred ?_ ?_
        · rw [map_sub, map_smul]; exact sub_mem hg (Submodule.smul_mem _ _ hfz.1)
        · rw [map_sub, map_smul, map_sub, map_smul, hfz.2, smul_eq_mul, mul_one, sub_self])
      refine ⟨c, u + c₀ • z, ?_, fun j hj => hc j (by push_cast at hj ⊢; omega)⟩
      rw [mul_add, ← add_assoc, ← hcu, mul_smul_comm]
      abel

/-! ### The standard basis of `O/(F)` and its coordinates -/

/-- The standard monomial basis of `O/(F)`. -/
def stdBasis (hf : MonicPolar f w) : Module.Basis (Fin w) k (ZRing W ⧸ Ideal.span {f}) :=
  (Pi.basisFun k (Fin w)).map (quotEquivF hf)

lemma stdBasis_apply (hf : MonicPolar f w) (j : Fin w) :
    stdBasis hf j = Ideal.Quotient.mk _ (zmon W (sw w j)) := by
  simp only [stdBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change Ideal.Quotient.mk _ (linMonW W w (Pi.single j 1)) = _
  rw [linMonW_apply]
  simp [Pi.single_apply]

lemma stdBasis_repr (hf : MonicPolar f w) {g : ZRing W} {c : Fin w → k} {u : ZRing W}
    (h : g = linMonW W w c + f * u) (j : Fin w) :
    (stdBasis hf).repr (Ideal.Quotient.mk _ g) j = c j := by
  have : Ideal.Quotient.mk (Ideal.span {f}) g = quotEquivF hf c := by
    change _ = Ideal.Quotient.mk _ (linMonW W w c)
    rw [Ideal.Quotient.eq, h, add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  rw [this, stdBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, Pi.basisFun_repr]

lemma stdBasis_repr_vanish (hf : MonicPolar f w) {g : ZRing W} {N : ℤ} (hg : resZ W g ∈ Fil W N)
    (j : Fin w) (hj : N < (sw w j : ℤ)) : (stdBasis hf).repr (Ideal.Quotient.mk _ g) j = 0 := by
  obtain ⟨c, u, h1, h2⟩ := decompF_le hf N g hg
  rw [stdBasis_repr hf h1, h2 j hj]

lemma linMonW_mem (c : Fin w → k) {N : ℤ} (hc : ∀ j, N < (sw w j : ℤ) → c j = 0) :
    resZ W (linMonW W w c) ∈ Fil W N := by
  rw [linMonW_apply, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  by_cases hj : N < (sw w j : ℤ)
  · rw [hc j hj, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _ (Fil_mono W (by omega) (zmon_Fil W (sw_ne_one w j)))

lemma lc_linMonW (c : Fin w → k) (j₀ : Fin w) :
    lc W (sw w j₀) (resZ W (linMonW W w c)) = c j₀ := by
  rw [linMonW_apply, map_sum, map_sum]
  rw [Finset.sum_eq_single j₀]
  · rw [map_smul, map_smul, lc_zmon W (sw_ne_one w j₀), smul_eq_mul, mul_one]
  · intro j _ hj
    rw [map_smul, map_smul, resZ_zmon W (sw_ne_one w j), lc_apply, Module.Basis.repr_self,
      Finsupp.single_apply, if_neg, smul_zero]
    intro e
    have := congrArg wt e
    rw [wt_wtIdx, wt_wtIdx] at this
    exact hj (sw_inj (by exact_mod_cast this))
  · intro h; exact absurd (Finset.mem_univ _) h

lemma stdBasis_repr_lead (hf : MonicPolar f w) {g : ZRing W} (j₀ : Fin w)
    (hg : resZ W g ∈ Fil W (sw w j₀)) :
    (stdBasis hf).repr (Ideal.Quotient.mk _ g) j₀ = lc W (sw w j₀) (resZ W g) := by
  obtain ⟨c, u, h1, h2⟩ := decompF_le hf (sw w j₀) g hg
  rw [stdBasis_repr hf h1]
  have hfu : resZ W (f * u) ∈ Fil W ((sw w j₀ : ℤ) - 1) := by
    have hmem : resZ W (f * u) ∈ Fil W (sw w j₀) := by
      have : f * u = g - linMonW W w c := by rw [h1]; ring
      rw [this, map_sub]
      exact sub_mem hg (linMonW_mem c h2)
    by_cases hu : u = 0
    · rw [hu, mul_zero, map_zero]; exact zero_mem _
    have hne' : resZ W u ≠ 0 := fun h0 => hu (resZ_injective W (by rw [h0, map_zero]))
    obtain ⟨t, ht, hlc⟩ := exists_top hne'
    have hq := zSupport W hlc
    have ht1 : t ≠ 1 := by have := wt_ne_one_of_nonneg hq; rwa [wt_wtIdx] at this
    have ht0 : 0 ≤ t := by
      have h := wt_wtIdx t; have hi := (wtIdx t).2.isLt; simp only [wt] at h; omega
    have hl : lc W (t + w) (resZ W (f * u)) = lc W t (resZ W u) := by
      rw [map_mul]; exact hf.shifts.lc_eq ht
    have hle : t + w ≤ sw w j₀ := by
      by_contra hlt
      push_neg at hlt
      rw [lc_eq_zero_of_mem (Fil_mono W (by omega) hmem)] at hl
      exact hlc hl.symm
    have hne : t + w ≠ sw w j₀ := by
      have := sw_mem w j₀
      intro e; rcases this with ⟨h3, _⟩ | h3 <;> omega
    have := hf.shifts.mem_Fil ht
    rw [map_mul]
    exact Fil_mono W (show t + (w : ℤ) ≤ (sw w j₀ : ℤ) - 1 by omega) this
  have : lc W (sw w j₀) (resZ W g) = c j₀ := by
    rw [h1, map_add, map_add, lc_linMonW, lc_eq_zero_of_mem hfu, add_zero]
  rw [this]

/-! ### The basis `U` adapted to `0 → O/(g) --f--> O/(fg) → O/(f) → 0` -/

variable {g : ZRing W} {w' : ℕ}

/-- Lifts: the monomials `m_i` (`i < w`) and `f·m'_j` (`j < w'`). -/
def liftU (f g : ZRing W) (w w' : ℕ) : Fin w ⊕ Fin w' → ZRing W :=
  Sum.elim (fun i => zmon W (sw w i)) (fun j => f * zmon W (sw w' j))

/-- Their pole orders. -/
def νU (w w' : ℕ) : Fin w ⊕ Fin w' → ℕ := Sum.elim (sw w) (fun j => w + sw w' j)

lemma liftU_mem (hf : MonicPolar f w) (x : Fin w ⊕ Fin w') :
    resZ W (liftU f g w w' x) ∈ Fil W (νU w w' x) ∧
      lc W (νU w w' x) (resZ W (liftU f g w w' x)) = 1 := by
  rcases x with i | j
  · exact ⟨zmon_Fil W (sw_ne_one w i), lc_zmon W (sw_ne_one w i)⟩
  · simp only [liftU, νU, Sum.elim_inr]
    rw [map_mul]
    have hb := zmon_Fil W (sw_ne_one w' j)
    have hm := mul_mem_Fil hf.mem hb
    have hl := lc_mul hf.mem hb
    push_cast
    refine ⟨hm, ?_⟩
    rw [hl, hf.lc_one, one_mul, lc_zmon W (sw_ne_one w' j)]

/-- The permutation ordering `liftU` by pole order: the blocks, with `w − 1 ↔ w` swapped. -/
def τU (w w' : ℕ) (hw : 2 ≤ w) (hw' : 2 ≤ w') : Fin w ⊕ Fin w' ≃ Fin (w + w') :=
  finSumFinEquiv.trans (Equiv.swap ⟨w - 1, by omega⟩ ⟨w, by omega⟩)

lemma sw_τU (hw : 2 ≤ w) (hw' : 2 ≤ w') (x : Fin w ⊕ Fin w') :
    sw (w + w') (τU w w' hw hw' x) = νU w w' x := by
  rcases x with i | j
  · have hi := i.isLt
    simp only [τU, Equiv.trans_apply, finSumFinEquiv_apply_left, νU, Sum.elim_inl,
      Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [Fin.ext_iff] at h1; simp only [Fin.val_castAdd] at h1
      unfold sw; simp only; split_ifs <;> omega
    · rw [Fin.ext_iff] at h2; simp only [Fin.val_castAdd] at h2; omega
    · rw [Fin.ext_iff] at h1 h2; simp only [Fin.val_castAdd] at h1 h2
      unfold sw; simp only [Fin.val_castAdd]; split_ifs <;> omega
  · have hj := j.isLt
    simp only [τU, Equiv.trans_apply, finSumFinEquiv_apply_right, νU, Sum.elim_inr,
      Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [Fin.ext_iff] at h1; simp only [Fin.val_natAdd] at h1; omega
    · rw [Fin.ext_iff] at h2; simp only [Fin.val_natAdd] at h2
      unfold sw; simp only; split_ifs <;> omega
    · rw [Fin.ext_iff] at h1 h2; simp only [Fin.val_natAdd] at h1 h2
      unfold sw; simp only [Fin.val_natAdd]; split_ifs <;> omega

variable (hf : MonicPolar f w) (hg : MonicPolar g w')

/-- The family `U` in `O/(fg)`. -/
def uFam (f g : ZRing W) (w w' : ℕ) : Fin w ⊕ Fin w' → ZRing W ⧸ Ideal.span {f * g} :=
  fun x => Ideal.Quotient.mk _ (liftU f g w w' x)

include hg in
/-- **`U` is unitriangular** in the standard basis of `O/(fg)`, after reordering by `τU`. -/
lemma det_uFam :
    (stdBasis (hf.mul hg)).det (uFam f g w w' ∘ (τU w w' hf.two_le hg.two_le).symm) = 1 := by
  rw [Module.Basis.det_apply, Matrix.det_of_upperTriangular]
  · refine Finset.prod_eq_one fun p _ => ?_
    rw [Module.Basis.toMatrix_apply, Function.comp_apply]
    set x := (τU w w' hf.two_le hg.two_le).symm p
    have hx : sw (w + w') p = νU w w' x := by
      rw [← sw_τU hf.two_le hg.two_le x, Equiv.apply_symm_apply]
    have hm := liftU_mem (g := g) (w' := w') hf x
    rw [← hx] at hm
    rw [uFam, stdBasis_repr_lead (hf.mul hg) p (by exact_mod_cast hm.1)]
    exact_mod_cast hm.2
  · intro q p hpq
    rw [Module.Basis.toMatrix_apply, Function.comp_apply]
    set x := (τU w w' hf.two_le hg.two_le).symm p
    have hx : sw (w + w') p = νU w w' x := by
      rw [← sw_τU hf.two_le hg.two_le x, Equiv.apply_symm_apply]
    have hm := liftU_mem (g := g) (w' := w') hf x
    rw [← hx] at hm
    have hlt : sw (w + w') p < sw (w + w') q := sw_lt_iff.mpr hpq
    exact stdBasis_repr_vanish (hf.mul hg) hm.1 q (by exact_mod_cast hlt)

lemma uFam_isBasis :
    LinearIndependent k (uFam f g w w' ∘ (τU w w' hf.two_le hg.two_le).symm) ∧
      Submodule.span k (Set.range (uFam f g w w' ∘ (τU w w' hf.two_le hg.two_le).symm)) = ⊤ :=
  (Module.Basis.is_basis_iff_det (stdBasis (hf.mul hg))).mpr (by rw [det_uFam hf hg]; exact isUnit_one)

/-- **The basis `U`** of `O/(fg)` adapted to `0 → O/(g) --f--> O/(fg) → O/(f) → 0`. -/
def basisU : Module.Basis (Fin w ⊕ Fin w') k (ZRing W ⧸ Ideal.span {f * g}) :=
  (Module.Basis.mk (uFam_isBasis hf hg).1 (uFam_isBasis hf hg).2.ge).reindex
    (τU w w' hf.two_le hg.two_le).symm

lemma basisU_apply (x : Fin w ⊕ Fin w') : basisU hf hg x = uFam f g w w' x := by
  simp [basisU]

/-- The family `v = (g·m_i) ⊔ (f·m'_j)`, image of the bases of `O/(f) ⊕ O/(g)`. -/
def vFam (f g : ZRing W) (w w' : ℕ) : Fin w ⊕ Fin w' → ZRing W ⧸ Ideal.span {f * g} :=
  Sum.elim (fun i => Ideal.Quotient.mk _ (g * zmon W (sw w i)))
    (fun j => Ideal.Quotient.mk _ (f * zmon W (sw w' j)))

lemma projF_basisU_inl (i : Fin w) : projF (k := k) f g (basisU hf hg (Sum.inl i)) = stdBasis hf i := by
  rw [basisU_apply, stdBasis_apply]; rfl

lemma projF_basisU_inr (j : Fin w') : projF (k := k) f g (basisU hf hg (Sum.inr j)) = 0 := by
  rw [basisU_apply]
  change Ideal.Quotient.mk _ (f * _) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

lemma repr_projF (y : ZRing W ⧸ Ideal.span {f * g}) (i : Fin w) :
    (stdBasis hf).repr (projF (k := k) f g y) i = (basisU hf hg).repr y (Sum.inl i) := by
  conv_lhs => rw [← (basisU hf hg).sum_repr y]
  rw [map_sum, map_sum, Fintype.sum_sum_type]
  simp only [map_smul, projF_basisU_inl, projF_basisU_inr, smul_zero, map_zero,
    Finset.sum_const_zero, add_zero, Module.Basis.repr_self, Finsupp.smul_apply]
  rw [Finset.sum_apply']
  simp [Finsupp.single_apply]

/-- **`U.det v = Nm_{V(f)}(g)`.** -/
theorem basisU_det_vFam :
    (basisU hf hg).det (vFam f g w w') = Algebra.norm k (Ideal.Quotient.mk (Ideal.span {f}) g) := by
  rw [Algebra.norm_eq_matrix_det (stdBasis hf), Module.Basis.det_apply]
  have hM : (basisU hf hg).toMatrix (vFam f g w w') =
      Matrix.fromBlocks (Algebra.leftMulMatrix (stdBasis hf) (Ideal.Quotient.mk _ g)) 0
        (Matrix.of fun j i => (basisU hf hg).repr (vFam f g w w' (Sum.inl i)) (Sum.inr j)) 1 := by
    ext a b
    rcases a with i' | j' <;> rcases b with i | j
    · rw [Module.Basis.toMatrix_apply, Matrix.fromBlocks_apply₁₁, Algebra.leftMulMatrix_eq_repr_mul,
        ← repr_projF hf hg, stdBasis_apply, ← map_mul]
      rfl
    · rw [Module.Basis.toMatrix_apply, Matrix.fromBlocks_apply₁₂]
      have : vFam f g w w' (Sum.inr j) = basisU hf hg (Sum.inr j) := by rw [basisU_apply]; rfl
      rw [this, Module.Basis.repr_self, Finsupp.single_apply, if_neg (by simp)]
      rfl
    · rw [Module.Basis.toMatrix_apply, Matrix.fromBlocks_apply₂₁]
      rfl
    · rw [Module.Basis.toMatrix_apply, Matrix.fromBlocks_apply₂₂]
      have : vFam f g w w' (Sum.inr j) = basisU hf hg (Sum.inr j) := by rw [basisU_apply]; rfl
      rw [this, Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
      by_cases h : j = j'
      · subst h; simp
      · rw [if_neg (by simp [h]), if_neg (Ne.symm h)]
  rw [hM, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-! ### Comparing the two adapted bases -/

/-- The permutation comparing the orderings of the two adapted bases. -/
def σU (w w' : ℕ) (hw : 2 ≤ w) (hw' : 2 ≤ w') : Perm (Fin (w + w')) :=
  (τU w w' hw hw').symm.trans
    ((Equiv.sumComm (Fin w) (Fin w')).trans ((τU w' w hw' hw).trans (finCongr (add_comm w' w))))

lemma sign_σU (w w' : ℕ) (hw : 2 ≤ w) (hw' : 2 ≤ w') :
    ((Perm.sign (σU w w' hw hw') : ℤ) : k) = (-1) ^ (w * w') := by
  set a : Fin (w + w') := ⟨w - 1, by omega⟩
  set b : Fin (w + w') := ⟨w, by omega⟩
  set a' : Fin (w' + w) := ⟨w' - 1, by omega⟩
  set b' : Fin (w' + w) := ⟨w', by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]; omega
  have hab' : a' ≠ b' := by simp [a', b', Fin.ext_iff]; omega
  have he : σU w w' hw hw' = ((Equiv.swap a b).trans (blockSwap w w')).trans
      (((finCongr (add_comm w' w)).symm.trans (Equiv.swap a' b')).trans (finCongr (add_comm w' w))) := by
    ext p
    simp only [σU, τU, blockSwap, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_swap,
      finCongr_symm, finCongr_apply, Fin.cast_cast, a, b, a', b']
    rfl
  rw [he, Perm.sign_trans, Perm.sign_trans, Perm.sign_symm_trans_trans, Perm.sign_swap hab,
    Perm.sign_swap hab']
  push_cast
  rw [sign_blockSwap, mul_comm w' w]
  ring

variable (hf : MonicPolar f w) (hg : MonicPolar g w')

/-- `O/(gf) ≃ O/(fg)`. -/
def commEquiv (f g : ZRing W) : (ZRing W ⧸ Ideal.span {g * f}) ≃ₗ[k] ZRing W ⧸ Ideal.span {f * g} :=
  (Ideal.quotientEquivAlgOfEq k (show Ideal.span {g * f} = Ideal.span {f * g} by
    rw [mul_comm])).toLinearEquiv

lemma commEquiv_mk (x : ZRing W) :
    commEquiv (k := k) f g (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := rfl

lemma stdBasis_comm :
    stdBasis (hf.mul hg) =
      ((stdBasis (hg.mul hf)).map (commEquiv f g)).reindex (finCongr (add_comm w' w)) := by
  refine Module.Basis.eq_of_apply_eq fun p => ?_
  rw [Module.Basis.reindex_apply, Module.Basis.map_apply, stdBasis_apply, stdBasis_apply,
    commEquiv_mk]
  congr 2
  unfold sw
  simp [add_comm]

include hf hg in
/-- **Weil reciprocity**: `Nm_{V(f)}(g) = (−1)^{w w'} · Nm_{V(g)}(f)` for functions with monic
polar parts of orders `w`, `w'` at `O`. -/
theorem weil_reciprocity :
    Algebra.norm k (Ideal.Quotient.mk (Ideal.span {f}) g) =
      (-1) ^ (w * w') * Algebra.norm k (Ideal.Quotient.mk (Ideal.span {g}) f) := by
  set U₁ := basisU hf hg
  set v := vFam f g w w'
  set U₂ := (basisU hg hf).map (commEquiv (k := k) f g)
  set U₂r := U₂.reindex (Equiv.sumComm (Fin w') (Fin w))
  set E := stdBasis (hf.mul hg) with hEdef
  set τ₁ := τU w w' hf.two_le hg.two_le
  set τ₂ : Fin w ⊕ Fin w' ≃ Fin (w + w') :=
    (Equiv.sumComm (Fin w) (Fin w')).trans ((τU w' w hg.two_le hf.two_le).trans
      (finCongr (add_comm w' w)))
  have h1 := basisU_det_vFam hf hg
  have h2 : U₂r.det v = Algebra.norm k (Ideal.Quotient.mk (Ideal.span {g}) f) := by
    rw [← basisU_det_vFam hg hf, Module.Basis.det_reindex, Module.Basis.det_map]
    congr 1
    funext x
    rcases x with j | i <;> rfl
  have h3 : U₁.det v = U₁.det U₂r * U₂r.det v := by
    conv_lhs => rw [(U₁.det).eq_smul_basis_det U₂r]
    rfl
  -- `U₁` and `U₂r` in the standard basis
  set E₁ := E.reindex τ₁.symm
  set E₂ := E.reindex τ₂.symm
  have hE₁ : E₁.det U₁ = 1 := by
    rw [Module.Basis.det_reindex]
    have : (⇑U₁ ∘ ⇑τ₁.symm) = uFam f g w w' ∘ τ₁.symm := by
      funext p; simp [U₁, basisU_apply]
    rw [this]; exact det_uFam hf hg
  have hE₂ : E₂.det U₂r = 1 := by
    rw [Module.Basis.det_reindex, hEdef, stdBasis_comm hf hg, Module.Basis.det_reindex,
      Module.Basis.det_map]
    have : (⇑(commEquiv (k := k) f g).symm ∘ ((⇑U₂r ∘ ⇑τ₂.symm) ∘ ⇑(finCongr (add_comm w' w)))) =
        uFam g f w' w ∘ (τU w' w hg.two_le hf.two_le).symm := by
      funext p
      simp only [Function.comp_apply, U₂r, U₂, τ₂, Module.Basis.reindex_apply,
        Module.Basis.map_apply, Equiv.symm_trans_apply, Equiv.sumComm_symm,
        Equiv.sumComm_apply, Sum.swap_swap, LinearEquiv.symm_apply_apply, basisU_apply,
        finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [this]; exact det_uFam hg hf
  have hU1 : U₁.det E₁ = 1 := by
    have := Basis_det_mul_det U₁ E₁
    rwa [hE₁, mul_one] at this
  have hEE : E₁.det E₂ = ((Perm.sign (σU w w' hf.two_le hg.two_le) : ℤ) : k) := by
    rw [Module.Basis.det_reindex]
    have : (⇑E₂ ∘ ⇑τ₁.symm) = ⇑E ∘ ⇑(σU w w' hf.two_le hg.two_le) := by
      funext p; simp [E₂, σU, τ₂, τ₁]
    rw [this, AlternatingMap.map_perm, Module.Basis.det_self, Units.smul_def, zsmul_eq_mul,
      mul_one]
  have h4 : U₁.det U₂r = (-1) ^ (w * w') := by
    have e1 : U₁.det U₂r = U₁.det E₁ * E₁.det U₂r := by
      conv_lhs => rw [(U₁.det).eq_smul_basis_det E₁]
      rfl
    have e2 : E₁.det U₂r = E₁.det E₂ * E₂.det U₂r := by
      conv_lhs => rw [(E₁.det).eq_smul_basis_det E₂]
      rfl
    rw [e1, e2, hU1, hEE, hE₂, sign_σU, one_mul, mul_one]
  rw [← h1, ← h2, h3, h4]

/-! ### Rational functions -/

include hf hg in
/-- **Weil reciprocity for rational functions** `φ = f₁/f₂`, `ψ = g₁/g₂` (all four with monic
polar parts), cleared of denominators:
`N_{f₁}(g₁) N_{f₂}(g₂) N_{g₁}(f₂) N_{g₂}(f₁) =
  (−1)^{(w₁+w₂)(w₁'+w₂')} N_{g₁}(f₁) N_{g₂}(f₂) N_{f₁}(g₂) N_{f₂}(g₁)`.
This is `φ(div ψ) = ψ(div φ)` multiplied out, with the tame symbol at `O`; note
`(w₁+w₂)(w₁'+w₂') ≡ ord_O φ · ord_O ψ (mod 2)`. -/
theorem weil_reciprocity_rational {f₂ g₂ : ZRing W} {w₂ w₂' : ℕ} (hf₂ : MonicPolar f₂ w₂)
    (hg₂ : MonicPolar g₂ w₂') :
    let N := fun (a b : ZRing W) => Algebra.norm k (Ideal.Quotient.mk (Ideal.span {a}) b)
    N f g * N f₂ g₂ * N g f₂ * N g₂ f =
      (-1) ^ ((w + w₂) * (w' + w₂')) * (N g f * N g₂ f₂ * N f g₂ * N f₂ g) := by
  intro N
  have e11 := weil_reciprocity hf hg
  have e22 := weil_reciprocity hf₂ hg₂
  have e12 := weil_reciprocity hf hg₂
  have e21 := weil_reciprocity hf₂ hg
  simp only [N]
  rw [e11, e22, show Algebra.norm k (Ideal.Quotient.mk (Ideal.span {g}) f₂) =
      (-1) ^ (w₂ * w') * Algebra.norm k (Ideal.Quotient.mk (Ideal.span {f₂}) g) by
    rw [e21, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp,
    show Algebra.norm k (Ideal.Quotient.mk (Ideal.span {g₂}) f) =
      (-1) ^ (w * w₂') * Algebra.norm k (Ideal.Quotient.mk (Ideal.span {f}) g₂) by
    rw [e12, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp]
  have : (w + w₂) * (w' + w₂') = w * w' + w₂ * w₂' + w₂ * w' + w * w₂' := by ring
  rw [this, pow_add, pow_add, pow_add]
  ring

end ArithCoh.UniversalWeierstrass
