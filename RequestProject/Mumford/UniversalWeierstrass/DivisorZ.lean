import RequestProject.Mumford.UniversalWeierstrass.C2Weights
import RequestProject.Mumford.UniversalWeierstrass.Deligne

/-!
# Divisors of functions on the affine chart, and the Deligne symbol

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §21 and the committed receipt.

Let `f ∈ O(D₊Z)` have pole order `w ≥ 2` at `O` with leading coefficient one: `f` is a section of
`𝒪(w·O)` with a "monic" polar part. Its divisor on the projective curve is

  `div f = V(f) − w·O`,  `V(f) ⊂ D₊(Z)`.

* `decompF`, `indepF`: `O(D₊Z) = ⊕_{j<w} k·m_{s(j)} ⊕ f·O(D₊Z)`. Here `m_n` is the monomial of
  pole order `n`, and `s(j)` runs over `{0, 2, 3, …, w−1, w+1}`. This generalises the case
  `f = H` (`C2Weights.lean`). The proof is the same pole-order induction.
* `zeroDivisor f`: `V(f)` as a finite divisor, free of rank `w = deg(div f)₊` over the base.
* `symbolOf f g = N_{V(f)}(g)`: the Deligne symbol `⟨div f, g⟩` in the norm convention, restricted
  to the affine part. `symbolOf_mul_right` is multiplicativity in `g` (the norm rule).

Not included here: Weil reciprocity `⟨f, g⟩ = ⟨g, f⟩` (with the contribution of `O`); see §21.
-/

noncomputable section

open Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### The standard monomials modulo `f` -/

/-- The pole orders `{0, 2, 3, …, w−1, w+1}` of the standard monomials modulo `f`. -/
def sw (w : ℕ) (j : Fin w) : ℕ := if (j : ℕ) = 0 then 0 else if (j : ℕ) + 1 < w then j + 1 else w + 1

lemma sw_ne_one (w : ℕ) (j : Fin w) : sw w j ≠ 1 := by
  unfold sw; split_ifs <;> omega

lemma sw_injective (w : ℕ) : Function.Injective (sw w) := by
  intro a b h
  apply Fin.ext
  have ha := a.isLt; have hb := b.isLt
  unfold sw at h
  split_ifs at h <;> omega

lemma sw_surj {w : ℕ} {n : ℕ} (hw : 2 ≤ w) (hn : (n < w ∧ n ≠ 1) ∨ n = w + 1) :
    ∃ j, sw w j = n := by
  rcases hn with ⟨h1, h2⟩ | rfl
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      exact ⟨⟨0, h1⟩, by simp [sw]⟩
    · have hlt : n - 1 < w := lt_of_le_of_lt (Nat.sub_le n 1) h1
      refine ⟨⟨n - 1, hlt⟩, ?_⟩
      simp only [sw]
      split_ifs with ha hb <;> omega
  · refine ⟨⟨w - 1, by omega⟩, ?_⟩
    simp only [sw]
    split_ifs with h1 h2
    · omega
    · omega
    · rfl

lemma sw_mem (w : ℕ) (j : Fin w) : (sw w j < w ∧ sw w j ≠ 1) ∨ sw w j = w + 1 := by
  have := j.isLt
  unfold sw; split_ifs <;> omega

/-- The monomial of pole order `n` on `D₊(Z)` (`n ≠ 1`). -/
def zmon (n : ℕ) : ZRing W := zBasis W (zIdx (wtIdx n))

lemma resZ_zmon {n : ℕ} (hn : n ≠ 1) : resZ W (zmon W n) = ovBasis W (wtIdx n) :=
  resZ_zIdx W _ (wtIdx_fst_nonneg (by omega) (by exact_mod_cast hn))

lemma lc_zmon {n : ℕ} (hn : n ≠ 1) : lc W n (resZ W (zmon W n)) = 1 := by
  rw [resZ_zmon W hn]
  have := lc_basis (W := W) (wtIdx (n : ℤ)); rwa [wt_wtIdx] at this

lemma zmon_Fil {n : ℕ} (hn : n ≠ 1) : resZ W (zmon W n) ∈ Fil W n := by
  rw [resZ_zmon W hn]
  exact basis_mem_Fil _ (by rw [wt_wtIdx])

/-- `c ↦ ∑ c_j m_{s(j)}`. -/
def linMonW (w : ℕ) : (Fin w → k) →ₗ[k] ZRing W :=
  Fintype.linearCombination k (fun j => zmon W (sw w j))

lemma linMonW_apply (w : ℕ) (c : Fin w → k) :
    linMonW W w c = ∑ j, c j • zmon W (sw w j) := by
  simp [linMonW, Fintype.linearCombination_apply]

/-! ### Functions with monic polar part -/

variable {W}

/-- `f` has pole order `w` at `O`, with leading coefficient one. -/
structure MonicPolar (f : ZRing W) (w : ℕ) : Prop where
  mem : resZ W f ∈ Fil W w
  lc_one : lc W w (resZ W f) = 1
  two_le : 2 ≤ w

variable {f : ZRing W} {w : ℕ} (hf : MonicPolar f w)

include hf in
lemma MonicPolar.shifts : Shifts W (LinearMap.mulLeft k (resZ W f)) w :=
  shifts_of_lc hf.mem hf.lc_one

include hf in
/-- **Existence**: every function on `D₊(Z)` is `∑ c_j m_{s(j)} + f·u`. -/
theorem decompF (g : ZRing W) : ∃ (c : Fin w → k) (u : ZRing W), g = linMonW W w c + f * u := by
  suffices key : ∀ n : ℕ, ∀ g : ZRing W, resZ W g ∈ Fil W ((n : ℤ) - 1) →
      ∃ (c : Fin w → k) (u : ZRing W), g = linMonW W w c + f * u by
    obtain ⟨w', hw'⟩ := exists_mem_Fil W (resZ W g)
    exact key (w' + 1).toNat g (Fil_mono W (by omega) hw')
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
    exact ⟨0, 0, by simp [this]⟩
  | succ n ih =>
    intro g hg
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring] at hg
    set c₀ := lc W n (resZ W g)
    by_cases hq : (wtIdx (n : ℤ)).1 < 0
    · have h0 : c₀ = 0 := by
        by_contra hne
        exact absurd (zSupport W hne) (by omega)
      exact ih g (mem_Fil_pred hg h0)
    push_neg at hq
    have hn1 : n ≠ 1 := by
      have := wt_ne_one_of_nonneg hq; rw [wt_wtIdx] at this; exact_mod_cast this
    by_cases hS : (n < w ∧ n ≠ 1) ∨ n = w + 1
    · obtain ⟨j, hj⟩ := sw_surj hf.two_le hS
      obtain ⟨c, u, hcu⟩ := ih (g - c₀ • zmon W (sw w j)) (by
        refine mem_Fil_pred ?_ ?_
        · rw [map_sub, map_smul, hj]
          exact sub_mem hg (Submodule.smul_mem _ _ (zmon_Fil W hn1))
        · rw [map_sub, map_smul, hj, map_sub, map_smul, lc_zmon W hn1, smul_eq_mul, mul_one,
            sub_self])
      refine ⟨c + Pi.single j c₀, u, ?_⟩
      have hs : linMonW W w (Pi.single j c₀) = c₀ • zmon W (sw w j) := by
        rw [linMonW_apply]; simp [Pi.single_apply]
      rw [map_add, hs]
      rw [sub_eq_iff_eq_add] at hcu
      rw [hcu]; abel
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
      obtain ⟨c, u, hcu⟩ := ih (g - c₀ • (f * z)) (by
        refine mem_Fil_pred ?_ ?_
        · rw [map_sub, map_smul]; exact sub_mem hg (Submodule.smul_mem _ _ hfz.1)
        · rw [map_sub, map_smul, map_sub, map_smul, hfz.2, smul_eq_mul, mul_one, sub_self])
      refine ⟨c, u + c₀ • z, ?_⟩
      rw [mul_add, ← add_assoc, ← hcu, mul_smul_comm]
      abel

include hf in
/-- **Uniqueness**: `∑ c_j m_{s(j)} = f·u` forces `u = 0` and `c = 0`. -/
theorem indepF (c : Fin w → k) (u : ZRing W) (h : linMonW W w c = f * u) : u = 0 ∧ c = 0 := by
  have hu : u = 0 := by
    by_contra hne
    have hne' : resZ W u ≠ 0 := fun h0 => hne (resZ_injective W (by rw [h0, map_zero]))
    obtain ⟨t, ht, hlc⟩ := exists_top hne'
    have hq := zSupport W hlc
    have ht1 : t ≠ 1 := by have := wt_ne_one_of_nonneg hq; rwa [wt_wtIdx] at this
    have ht0 : 0 ≤ t := by
      have h := wt_wtIdx t; have hi := (wtIdx t).2.isLt; simp only [wt] at h; omega
    have h1 : lc W (t + w) (resZ W (f * u)) = lc W t (resZ W u) := by
      rw [map_mul]; exact hf.shifts.lc_eq ht
    have h2 : lc W (t + w) (resZ W (linMonW W w c)) = 0 := by
      rw [linMonW_apply, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, map_smul, resZ_zmon W (sw_ne_one w i), lc_apply, Module.Basis.repr_self,
        Finsupp.single_apply, if_neg, smul_zero]
      intro e
      have := congrArg wt e
      rw [wt_wtIdx, wt_wtIdx] at this
      have hm := sw_mem w i
      rcases hm with ⟨h3, _⟩ | h3 <;> omega
    rw [h, h1] at h2
    exact hlc h2
  refine ⟨hu, ?_⟩
  rw [hu, mul_zero, linMonW_apply] at h
  have hinj : Function.Injective (fun j : Fin w => wtIdx (sw w j : ℤ)) := by
    intro a b hab
    apply sw_injective w
    have h1 := congrArg wt hab
    simp only [wt_wtIdx] at h1
    exact_mod_cast h1
  have hli0 := (ovBasis W).linearIndependent.comp _ hinj
  have hcomp : (⇑(ovBasis W) ∘ fun j : Fin w => wtIdx (sw w j : ℤ)) =
      ⇑(resZ W).toLinearMap ∘ fun j => zmon W (sw w j) := by
    funext j
    simp only [Function.comp_apply, AlgHom.toLinearMap_apply]
    rw [resZ_zmon W (sw_ne_one w j)]
  rw [hcomp] at hli0
  have hli := LinearIndependent.of_comp _ hli0
  rw [Fintype.linearIndependent_iff] at hli
  funext i
  exact hli c h i

/-! ### The zero divisor `V(f)` -/

/-- `k^w ≃ O(D₊Z)/(f)`. -/
def quotEquivF : (Fin w → k) ≃ₗ[k] (ZRing W ⧸ Ideal.span {f}) :=
  LinearEquiv.ofBijective (((Ideal.span {f}).mkQ).restrictScalars k ∘ₗ
      linMonW W w) (by
    constructor
    · intro c c' h
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
        Submodule.mkQ_apply] at h
      rw [Submodule.Quotient.eq, Ideal.mem_span_singleton'] at h
      obtain ⟨u, hu⟩ := h
      have := (indepF hf (c - c') u (by rw [map_sub, ← hu]; ring)).2
      exact sub_eq_zero.mp this
    · intro q
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨c, u, hcu⟩ := decompF hf g
      refine ⟨c, ?_⟩
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
        Submodule.mkQ_apply]
      show Ideal.Quotient.mk _ _ = _
      rw [Ideal.Quotient.eq, hcu, sub_add_cancel_left]
      exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))

/-- **The zero divisor `V(f)`**, finite free of rank `w` over the base. -/
def zeroDivisor : FiniteDivisor (k := k) (ZRing W) where
  J := Ideal.span {f}
  d := w
  basis := (Pi.basisFun k (Fin w)).map (quotEquivF hf)

/-- **The Deligne symbol** `⟨div f, g⟩ = N_{V(f)}(g)`, on the affine part. -/
def symbolOf (g : ZRing W) : pairing (zeroDivisor hf) (ZRing W) := pairingOf (zeroDivisor hf) g

/-- Multiplicativity in the second slot: `⟨f, g g'⟩ = Nm_{V(f)}(g) ⟨f, g'⟩`. -/
theorem symbolOf_mul_right (g g' : ZRing W) :
    symbolOf hf (g * g') = Algebra.norm k (Ideal.Quotient.mk (Ideal.span {f}) g) • symbolOf hf g' := by
  rw [symbolOf, symbolOf, ← smul_eq_mul, pairingOf_smul]
  rfl

/-- `V(f)` has degree `w`. -/
lemma zeroDivisor_d : (zeroDivisor hf).d = w := rfl

end ArithCoh.UniversalWeierstrass
