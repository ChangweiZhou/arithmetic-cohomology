import RequestProject.Mumford.UniversalWeierstrass.Cech
import RequestProject.Mumford.UniversalWeierstrass.Deligne

/-!
# The pole-order filtration at `O`, and the sheaves `𝒪(n·O)` on the chart at infinity

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §15 and the committed receipt.

The overlap ring `O(D₊Y ∩ D₊Z)` has the `k`-basis `x^i y^m` (`m ∈ ℤ`, `i < 3`). Give `x^i y^m` the
weight `wt (m, i) = 3m + 2i`. Distinct indices have distinct weights. Let `Fil w` be the span of the
monomials of weight `≤ w`.

* `mul_mem_Fil`, `lc_mul`: the filtration is multiplicative, and the leading coefficient is
  multiplicative. The relation `x³ = y² + …` has leading coefficient one.
* `range_resY_eq`: `O(D₊Y) = Fil 0`.
* `resY_mem_Fil_of_mem_IO_pow`: the `n`-th power of the ideal `I_O` of the zero section lands in
  `Fil (−n)`.

**The sheaf `𝒪(n·O)`.** On `D₊(Y)` its sections are the fractional ideal `I_O^{-n}`, that is,
the functions `h` on `D₊Y ∖ O` with `h · I_O^n ⊆ O(D₊Y)`. This is `Mtw W n`, defined exactly so
and without reference to weights. The main theorem identifies it:

* `Mtw_eq_Fil : Mtw W n = Fil W n`. A section of `𝒪(n·O)` near `O` is exactly a function with
  pole order `≤ n` at `O`. This holds for every `n`, including `3 ∤ n`.
-/

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace ArithCoh.UniversalWeierstrass

/-! ### Weights of monomials -/

/-- The pole order at `O` of `x^i y^m`. -/
def wt (q : ℤ × Fin 3) : ℤ := 3 * q.1 + 2 * ((q.2 : ℕ) : ℤ)

/-- The unique monomial of weight `w`. -/
def wtIdx (w : ℤ) : ℤ × Fin 3 :=
  ((w - 2 * ((2 * w) % 3)) / 3, ⟨((2 * w) % 3).toNat, by omega⟩)

lemma wt_wtIdx (w : ℤ) : wt (wtIdx w) = w := by
  simp only [wt, wtIdx]
  have h0 : (0 : ℤ) ≤ (2 * w) % 3 := Int.emod_nonneg _ (by norm_num)
  rw [Int.toNat_of_nonneg h0]
  omega

lemma wt_injective : Function.Injective wt := by
  rintro ⟨m, i⟩ ⟨m', i'⟩ h
  simp only [wt] at h
  have hi := i.isLt
  have hi' := i'.isLt
  have : (i : ℕ) = i' := by omega
  have hm : m = m' := by omega
  rw [hm, Fin.ext this]

lemma wtIdx_wt (q : ℤ × Fin 3) : wtIdx (wt q) = q :=
  wt_injective (wt_wtIdx _)

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### The filtration -/

/-- The span of the monomials of weight `≤ w`. -/
def Fil (w : ℤ) : Submodule k (OvRing W) := Submodule.span k (ovBasis W '' {q | wt q ≤ w})

variable {W}

lemma mem_Fil {w : ℤ} {h : OvRing W} :
    h ∈ Fil W w ↔ ∀ q, w < wt q → (ovBasis W).repr h q = 0 := by
  rw [Fil, Module.Basis.mem_span_image]
  constructor
  · intro hs q hq
    by_contra hne
    have := hs (Finsupp.mem_support_iff.mpr hne)
    simp only [Set.mem_setOf_eq] at this
    omega
  · intro H q hq
    simp only [Set.mem_setOf_eq]
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp hq) (H q (by omega))

lemma basis_mem_Fil {w : ℤ} (q : ℤ × Fin 3) (hq : wt q ≤ w) : ovBasis W q ∈ Fil W w :=
  Submodule.subset_span ⟨q, hq, rfl⟩

variable (W) in
lemma Fil_mono {a b : ℤ} (hab : a ≤ b) : Fil W a ≤ Fil W b :=
  Submodule.span_mono (Set.image_mono fun q (hq : wt q ≤ a) => show wt q ≤ b by omega)

variable (W) in
/-- The leading coefficient in weight `w`. -/
def lc (w : ℤ) : OvRing W →ₗ[k] k := Finsupp.lapply (wtIdx w) ∘ₗ (ovBasis W).repr.toLinearMap

lemma lc_apply (w : ℤ) (h : OvRing W) : lc W w h = (ovBasis W).repr h (wtIdx w) := rfl

lemma lc_basis (q : ℤ × Fin 3) : lc W (wt q) (ovBasis W q) = 1 := by
  rw [lc_apply, wtIdx_wt, Module.Basis.repr_self, Finsupp.single_eq_same]

lemma lc_eq_zero_of_mem {w : ℤ} {h : OvRing W} (hh : h ∈ Fil W (w - 1)) : lc W w h = 0 := by
  rw [lc_apply]
  exact mem_Fil.mp hh _ (by rw [wt_wtIdx]; omega)

lemma mem_Fil_pred {w : ℤ} {h : OvRing W} (hh : h ∈ Fil W w) (h0 : lc W w h = 0) :
    h ∈ Fil W (w - 1) := by
  rw [mem_Fil] at hh ⊢
  intro q hq
  rcases lt_or_eq_of_le (show w ≤ wt q by omega) with hlt | heq
  · exact hh q hlt
  · rw [lc_apply, show wtIdx w = q by rw [heq, wtIdx_wt]] at h0
    exact h0

lemma wt_le_of_mem_support {w : ℤ} {h : OvRing W} (hh : h ∈ Fil W w) {q : ℤ × Fin 3}
    (hq : q ∈ ((ovBasis W).repr h).support) : wt q ≤ w := by
  by_contra hlt
  exact (Finsupp.mem_support_iff.mp hq) (mem_Fil.mp hh q (by omega))

variable (W) in
lemma exists_mem_Fil (h : OvRing W) : ∃ w : ℤ, h ∈ Fil W w := by
  refine ⟨∑ q ∈ ((ovBasis W).repr h).support, |wt q|, mem_Fil.mpr fun q hq => ?_⟩
  by_contra hne
  have hs : q ∈ ((ovBasis W).repr h).support := Finsupp.mem_support_iff.mpr hne
  have h1 : |wt q| ≤ ∑ q ∈ ((ovBasis W).repr h).support, |wt q| :=
    Finset.single_le_sum (f := fun q => |wt q|) (fun _ _ => abs_nonneg _) hs
  have h2 := le_abs_self (wt q)
  omega

/-! ### Operators shifting the weight with leading coefficient one -/

variable (W) in
/-- `T` raises weights by `s`, with leading coefficient one on monomials. -/
structure Shifts (T : OvRing W →ₗ[k] OvRing W) (s : ℤ) : Prop where
  mem : ∀ q, T (ovBasis W q) ∈ Fil W (wt q + s)
  lead : ∀ q, lc W (wt q + s) (T (ovBasis W q)) = 1

namespace Shifts

variable {T T' : OvRing W →ₗ[k] OvRing W} {s s' : ℤ}

lemma mem_Fil (hT : Shifts W T s) {w : ℤ} {h : OvRing W} (hh : h ∈ Fil W w) :
    T h ∈ Fil W (w + s) := by
  rw [Fil] at hh
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    exact Fil_mono W (by simp only [Set.mem_setOf_eq] at hq; omega) (hT.mem q)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

lemma lc_eq (hT : Shifts W T s) {w : ℤ} {h : OvRing W} (hh : h ∈ Fil W w) :
    lc W (w + s) (T h) = lc W w h := by
  conv_lhs => rw [← (ovBasis W).linearCombination_repr h]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single (wtIdx w)]
  · have := hT.lead (wtIdx w)
    rw [wt_wtIdx] at this
    rw [this, mul_one, lc_apply]
  · intro q hq hne
    have hwq := wt_le_of_mem_support hh hq
    have hlt : wt q < w := lt_of_le_of_ne hwq (fun e => hne (by rw [← e, wtIdx_wt]))
    rw [lc_eq_zero_of_mem (Fil_mono W (by omega) (hT.mem q)), mul_zero]
  · intro hn
    rw [Finsupp.notMem_support_iff.mp hn, zero_mul]

lemma comp (hT : Shifts W T s) (hT' : Shifts W T' s') : Shifts W (T' ∘ₗ T) (s + s') where
  mem q := by rw [← add_assoc]; exact hT'.mem_Fil (hT.mem q)
  lead q := by
    rw [LinearMap.comp_apply, ← add_assoc, hT'.lc_eq (hT.mem q), hT.lead q]

lemma id : Shifts W LinearMap.id 0 where
  mem q := by rw [add_zero]; exact basis_mem_Fil q le_rfl
  lead q := by rw [add_zero]; exact lc_basis q

end Shifts

/-! ### Multiplication by `y` and by `x` -/

lemma ovY_mul_basis (n m : ℤ) (i : Fin 3) :
    ovY W n * ovBasis W (m, i) = ovBasis W (n + m, i) := by
  rw [ovBasis_apply, ovBasis_apply, ovY_add, mul_assoc]

lemma shifts_ovY (n : ℤ) : Shifts W (LinearMap.mulLeft k (ovY W n)) (3 * n) where
  mem q := by
    obtain ⟨m, i⟩ := q
    rw [LinearMap.mulLeft_apply, ovY_mul_basis]
    exact basis_mem_Fil _ (by simp only [wt]; omega)
  lead q := by
    obtain ⟨m, i⟩ := q
    rw [LinearMap.mulLeft_apply, ovY_mul_basis,
      show wt (m, i) + 3 * n = wt (n + m, i) by simp only [wt]; ring]
    exact lc_basis _

/-- `x · x² y^m`, expanded in the monomial basis. -/
lemma root_mul_basis_two (m : ℤ) :
    AdjoinRoot.root (ovPoly W) * ovBasis W (m, 2) =
      ovBasis W (m + 2, 0) + W.a₁ • ovBasis W (m + 1, 1) + W.a₃ • ovBasis W (m + 1, 0) -
        W.a₂ • ovBasis W (m, 2) - W.a₄ • ovBasis W (m, 1) - W.a₆ • ovBasis W (m, 0) := by
  simp only [ovBasis_apply, Algebra.smul_def, ovY_add]
  have h := ov_relation W
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
  rw [show ovY W 2 = ovY W 1 ^ 2 by rw [ovY_pow]; norm_num]
  linear_combination ovY W m * h

lemma root_mul_basis_zero (m : ℤ) :
    AdjoinRoot.root (ovPoly W) * ovBasis W (m, 0) = ovBasis W (m, 1) := by
  simp only [ovBasis_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one]; ring

lemma root_mul_basis_one (m : ℤ) :
    AdjoinRoot.root (ovPoly W) * ovBasis W (m, 1) = ovBasis W (m, 2) := by
  simp only [ovBasis_apply, Fin.val_one, Fin.val_two]; ring

lemma shifts_root : Shifts W (LinearMap.mulLeft k (AdjoinRoot.root (ovPoly W))) 2 where
  mem q := by
    obtain ⟨m, ⟨_ | _ | _ | i, hi⟩⟩ := q
    · rw [LinearMap.mulLeft_apply, show (⟨0, hi⟩ : Fin 3) = 0 from rfl, root_mul_basis_zero]
      exact basis_mem_Fil _ (by simp [wt] <;> omega)
    · rw [LinearMap.mulLeft_apply, show (⟨1, hi⟩ : Fin 3) = 1 from rfl, root_mul_basis_one]
      exact basis_mem_Fil _ (by simp [wt] <;> omega)
    · rw [LinearMap.mulLeft_apply, show (⟨2, hi⟩ : Fin 3) = 2 from rfl, root_mul_basis_two]
      have h2 : wt (m, (2 : Fin 3)) + 2 = 3 * m + 6 := by simp [wt]; ring
      rw [h2]
      refine sub_mem (sub_mem (sub_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_
      · exact basis_mem_Fil _ (by simp [wt] <;> omega)
      all_goals exact Submodule.smul_mem _ _ (basis_mem_Fil _ (by simp [wt] <;> omega))
    · omega
  lead q := by
    obtain ⟨m, ⟨_ | _ | _ | i, hi⟩⟩ := q
    · rw [LinearMap.mulLeft_apply, show (⟨0, hi⟩ : Fin 3) = 0 from rfl, root_mul_basis_zero,
        show wt (m, 0) + 2 = wt (m, 1) by simp [wt]]
      exact lc_basis _
    · rw [LinearMap.mulLeft_apply, show (⟨1, hi⟩ : Fin 3) = 1 from rfl, root_mul_basis_one,
        show wt (m, 1) + 2 = wt (m, 2) by simp [wt] <;> ring]
      exact lc_basis _
    · rw [LinearMap.mulLeft_apply, show (⟨2, hi⟩ : Fin 3) = 2 from rfl, root_mul_basis_two,
        show wt (m, 2) + 2 = wt (m + 2, 0) by simp [wt] <;> ring, lc_apply, wtIdx_wt]
      simp only [map_add, map_sub, map_smul, Module.Basis.repr_self, Finsupp.coe_add,
        Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Finsupp.single_apply, Prod.mk.injEq, smul_eq_mul]
      simp
    · omega

lemma shifts_pow {T : OvRing W →ₗ[k] OvRing W} {s : ℤ} (hT : Shifts W T s) (j : ℕ) :
    Shifts W (T ^ j) (j * s) := by
  induction j with
  | zero => simpa using (Shifts.id (W := W))
  | succ j ih =>
    rw [pow_succ', Module.End.mul_eq_comp, show ((j + 1 : ℕ) : ℤ) * s = j * s + s by push_cast; ring]
    exact ih.comp hT

lemma mulLeft_pow (a : OvRing W) (j : ℕ) :
    LinearMap.mulLeft k a ^ j = LinearMap.mulLeft k (a ^ j) := by
  induction j with
  | zero => ext; simp
  | succ j ih =>
    rw [pow_succ', ih, Module.End.mul_eq_comp]
    ext x; simp [pow_succ']

lemma shifts_basis (q : ℤ × Fin 3) : Shifts W (LinearMap.mulLeft k (ovBasis W q)) (wt q) := by
  obtain ⟨m, i⟩ := q
  have h1 := (shifts_pow (shifts_root (W := W)) i).comp (shifts_ovY (W := W) m)
  rw [mulLeft_pow] at h1
  have e : LinearMap.mulLeft k (ovY W m) ∘ₗ LinearMap.mulLeft k (AdjoinRoot.root (ovPoly W) ^ (i : ℕ))
      = LinearMap.mulLeft k (ovBasis W (m, i)) := by
    ext x; simp [ovBasis_apply]
  rw [e, show ((i : ℕ) : ℤ) * 2 + 3 * m = wt (m, i) by simp [wt]; ring] at h1
  exact h1

/-! ### Multiplicativity -/

theorem mul_mem_Fil {a b : ℤ} {h g : OvRing W} (hh : h ∈ Fil W a) (hg : g ∈ Fil W b) :
    h * g ∈ Fil W (a + b) := by
  rw [Fil] at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    rw [mul_comm]
    exact Fil_mono W (by simp only [Set.mem_setOf_eq] at hq; omega) ((shifts_basis q).mem_Fil hh)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem lc_mul {a b : ℤ} {h g : OvRing W} (hh : h ∈ Fil W a) (hg : g ∈ Fil W b) :
    lc W (a + b) (h * g) = lc W a h * lc W b g := by
  conv_lhs => rw [← (ovBasis W).linearCombination_repr g]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, map_sum]
  simp only [mul_smul_comm, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single (wtIdx b)]
  · have := (shifts_basis (W := W) (wtIdx b)).lc_eq hh
    rw [wt_wtIdx, LinearMap.mulLeft_apply, mul_comm] at this
    rw [this, lc_apply b g, mul_comm]
  · intro q hq hne
    have hwq := wt_le_of_mem_support hg hq
    have hlt : wt q < b := lt_of_le_of_ne hwq (fun e => hne (by rw [← e, wtIdx_wt]))
    have hm := (shifts_basis (W := W) q).mem_Fil hh
    rw [LinearMap.mulLeft_apply, mul_comm] at hm
    rw [lc_eq_zero_of_mem (Fil_mono W (by omega) hm), mul_zero]
  · intro hn
    rw [Finsupp.notMem_support_iff.mp hn, zero_mul]

/-! ### The chart at infinity -/

lemma wt_jY (p : ℕ × Fin 3) : wt (jY p) = -3 * (p.1 : ℤ) - (p.2 : ℕ) := by
  simp only [wt, jY]; ring

variable (W) in
lemma resY_mem_Fil (g : YRing W) : resY W g ∈ Fil W 0 := by
  rw [mem_Fil]
  intro q hq
  rw [repr_resY]
  refine Finsupp.mapDomain_notin_range _ _ ?_
  rintro ⟨p, rfl⟩
  rw [wt_jY] at hq
  omega

lemma mem_range_resY {h : OvRing W} (hh : h ∈ Fil W 0) : ∃ g, resY W g = h := by
  rw [Fil] at hh
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨m, i⟩, hq, rfl⟩ := hx
    simp only [Set.mem_setOf_eq, wt] at hq
    refine ⟨yBasis W ((-m - (i : ℕ)).toNat, i), ?_⟩
    rw [resY_basis, Int.toNat_of_nonneg (by omega)]
    congr 2; ring
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, map_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨a, rfl⟩ := hx; exact ⟨c • a, map_smul _ _ _⟩

variable (W) in
/-- **`O(D₊Y)` is the span of the monomials of non-positive weight.** -/
theorem range_resY_eq : Set.range (resY W) = Fil W 0 := by
  ext h
  exact ⟨by rintro ⟨g, rfl⟩; exact resY_mem_Fil W g, mem_range_resY⟩

/-! ### The ideal of the zero section -/

variable (W) in
/-- The ideal `I_O` of the zero section in `O(D₊Y)`. -/
abbrev IO : Ideal (YRing W) := RingHom.ker (zeroSectionHom W)

lemma zeroSectionHom_eq_repr (g : YRing W) : zeroSectionHom W g = (yBasis W).repr g (0, 0) := by
  have : (zeroSectionHom W).toLinearMap =
      Finsupp.lapply ((0 : ℕ), (0 : Fin 3)) ∘ₗ (yBasis W).repr.toLinearMap := by
    refine (yBasis W).ext fun p => ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.lapply_apply,
      Finsupp.single_apply, AlgHom.toLinearMap_apply]
    obtain ⟨n, ⟨i, hi⟩⟩ := p
    rw [yBasis_apply]
    simp only [map_mul, map_pow, zeroSectionHom, AdjoinRoot.liftAlgHom_of,
      AdjoinRoot.liftAlgHom_root, Polynomial.aeval_X]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases Nat.eq_zero_or_pos i with rfl | hi'
      · simp
      · rw [if_neg (by simp only [Prod.mk.injEq, Fin.ext_iff]; omega)]
        simp [zero_pow (Nat.pos_iff_ne_zero.mp hi')]
    · rw [if_neg (by simp only [Prod.mk.injEq]; omega)]
      simp [zero_pow (Nat.pos_iff_ne_zero.mp hn)]
  exact LinearMap.congr_fun this g

lemma repr_resY_zero (g : YRing W) :
    (ovBasis W).repr (resY W g) (0, 0) = (yBasis W).repr g (0, 0) := by
  rw [repr_resY, show ((0 : ℤ), (0 : Fin 3)) = jY (0, 0) by simp [jY],
    Finsupp.mapDomain_apply jY_injective]

lemma resY_mem_Fil_neg_one {g : YRing W} (hg : g ∈ IO W) : resY W g ∈ Fil W (-1) := by
  have h0 : lc W 0 (resY W g) = 0 := by
    rw [lc_apply, show wtIdx 0 = ((0 : ℤ), (0 : Fin 3)) by
        have h := wtIdx_wt ((0 : ℤ), (0 : Fin 3)); simpa [wt] using h,
      repr_resY_zero, ← zeroSectionHom_eq_repr]
    exact hg
  have := mem_Fil_pred (resY_mem_Fil W g) h0
  simpa using this

/-- **`I_O^n` lands in `Fil (−n)`.** -/
theorem resY_mem_Fil_of_mem_IO_pow {n : ℕ} {g : YRing W} (hg : g ∈ IO W ^ n) :
    resY W g ∈ Fil W (-n) := by
  induction n generalizing g with
  | zero => simpa using resY_mem_Fil W g
  | succ n ih =>
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [map_mul, show (-((n + 1 : ℕ) : ℤ)) = -n + -1 by push_cast; ring]
      exact mul_mem_Fil (ih ha) (resY_mem_Fil_neg_one hb)
    · rw [map_add]; exact add_mem hx hy

lemma root_mem_IO : AdjoinRoot.root (yPoly W) ∈ IO W := by
  simp [IO, RingHom.mem_ker, zeroSectionHom]

lemma resY_root_eq : resY W (AdjoinRoot.root (yPoly W)) = ovBasis W (-1, 1) := by
  rw [resY_root, ovBasis_apply]; simp [mul_comm]

/-! ### The sheaf `𝒪(n·O)` on `D₊(Y)` -/

variable (W) in
/-- **Sections of `𝒪(n·O)` over `D₊(Y)`**: the fractional ideal `I_O^{-n}`, i.e. the functions
`h` on `D₊Y ∖ O` with `h · I_O^n ⊆ O(D₊Y)`. -/
def Mtw (n : ℕ) : Submodule k (OvRing W) where
  carrier := {h | ∀ g ∈ IO W ^ n, h * resY W g ∈ Set.range (resY W)}
  add_mem' {a b} ha hb g hg := by
    obtain ⟨x, hx⟩ := ha g hg
    obtain ⟨y, hy⟩ := hb g hg
    exact ⟨x + y, by rw [map_add, hx, hy, add_mul]⟩
  zero_mem' g _ := ⟨0, by rw [map_zero, zero_mul]⟩
  smul_mem' c a ha g hg := by
    obtain ⟨x, hx⟩ := ha g hg
    exact ⟨c • x, by rw [map_smul, hx, smul_mul_assoc]⟩

lemma Fil_le_Mtw (n : ℕ) : Fil W n ≤ Mtw W n := by
  intro h hh g hg
  rw [range_resY_eq]
  have := mul_mem_Fil hh (resY_mem_Fil_of_mem_IO_pow hg)
  simpa using this

lemma Mtw_step {n : ℕ} {w : ℤ} (hw : (n : ℤ) < w) {h : OvRing W} (hM : h ∈ Mtw W n)
    (hF : h ∈ Fil W w) : h ∈ Fil W (w - 1) := by
  refine mem_Fil_pred hF ?_
  set e := ovBasis W (-1, 1)
  set p := (w - 1).toNat
  have hp : (p : ℤ) = w - 1 := Int.toNat_of_nonneg (by omega)
  have hg : AdjoinRoot.root (yPoly W) ^ p ∈ IO W ^ n :=
    Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow (root_mem_IO (W := W)) p)
  obtain ⟨g, hg'⟩ := hM _ hg
  rw [map_pow, resY_root_eq] at hg'
  have h1 : e * (h * e ^ p) ∈ Fil W (-1) := by
    have := (shifts_basis (W := W) (-1, 1)).mem_Fil (hg' ▸ resY_mem_Fil W g)
    simpa [wt, e] using this
  have h2 : lc W 0 (e * (h * e ^ p)) = lc W w h := by
    have hs := shifts_pow (shifts_basis (W := W) (-1, 1)) (p + 1)
    rw [mulLeft_pow] at hs
    have := hs.lc_eq hF
    rw [show w + ((p + 1 : ℕ) : ℤ) * wt (-1, 1) = 0 by simp [wt]; omega,
      LinearMap.mulLeft_apply] at this
    rw [← this]
    congr 1
    ring
  rw [← h2]
  exact lc_eq_zero_of_mem (by simpa using h1)

/-- **`𝒪(n·O)` near `O` is the pole-order filtration**: `I_O^{-n} = Fil n`. -/
theorem Mtw_eq_Fil (n : ℕ) : Mtw W n = Fil W n := by
  refine le_antisymm (fun h hM => ?_) (Fil_le_Mtw n)
  obtain ⟨w, hw⟩ := exists_mem_Fil W h
  rcases le_or_gt w n with hle | hlt
  · exact Fil_mono W hle hw
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, w = n + d := ⟨(w - n).toNat, by omega⟩
    subst hd
    clear hlt
    induction d with
    | zero => simpa using hw
    | succ d ih =>
      apply ih
      have := Mtw_step (show (n : ℤ) < n + (d + 1 : ℕ) by omega) hM hw
      rwa [show (n : ℤ) + ((d + 1 : ℕ) : ℤ) - 1 = n + d by push_cast; ring] at this

end ArithCoh.UniversalWeierstrass
