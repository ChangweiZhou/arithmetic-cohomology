import RequestProject.Mumford.UniversalWeierstrass.Weight
import RequestProject.Mumford.UniversalWeierstrass.Omega

/-!
# The zero section `O` as an effective Cartier divisor, and the divisors `n·O`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §15 and the committed receipt.

On the chart at infinity `D₊(Y) = Spec k[x', z]/(F)`, the zero section is `I_O = ker σ_O`.
* `IO_eq_span`: `I_O = (x', z)`.
* `zY_mul_vY`: `z · v = x'³` with `v = 1 + a₁x' + a₃z − a₂x'² − a₄zx' − a₆z²`, and
  `span_v_xp_zY : (v, x', z) = (1)`. So `D(v), D(x'), D(z)` cover `D₊(Y)`.
* **The Cartier property of `O`** (`IO_isLocallyPrincipal`): on `D(v)`, `I_O = (x')` with `x'` a
  non-zero-divisor; on `D(x')` and `D(z)`, `I_O = (1)`. On `D₊(Z)` the section `O` does not occur.
* `zY_mem_IO_pow_three`: `z ∈ I_O³`, by the local-global principle on this cover.
* `mem_IO_pow_iff`: `g ∈ I_O^j ↔ g| ∈ Fil (−j)`. The `j`-th power of `I_O` is the ideal of
  functions vanishing to order `≥ j` at `O`.
* `IO_pow_smul_MtwY`: `I_O^j · 𝒪((n+j)·O) = 𝒪(n·O)`. So `𝒪(n·O)` is invertible, and
  `L(−O) = I_O · L`.
* `nODiv W n`: the divisor `n·O = V(I_O^n)`, finite free of rank `n` over the base.
* `norm_nODiv`: `Nm_{O_{nO}/k}(u) = u(O)^n`.
-/

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-- `x'` on `D₊(Y)`. -/
abbrev xp : YRing W := AdjoinRoot.root (yPoly W)

/-- The local unit `v = x'³/z` near `O`. -/
def vY : YRing W :=
  1 + algebraMap k _ W.a₁ * xp W + algebraMap k _ W.a₃ * zY W - algebraMap k _ W.a₂ * xp W ^ 2 -
    algebraMap k _ W.a₄ * zY W * xp W - algebraMap k _ W.a₆ * zY W ^ 2

lemma resY_xp : resY W (xp W) = ovBasis W (-1, 1) := resY_root_eq

lemma resY_xp' : resY W (xp W) = AdjoinRoot.root (ovPoly W) * ovY W (-1) := resY_root W

lemma resY_zY : resY W (zY W) = ovY W (-1) := algebraMap_zY W

/-- **`z · v = x'³`** on `D₊(Y)`. -/
lemma zY_mul_vY : zY W * vY W = xp W ^ 3 := by
  apply resY_injective W
  have hr := ov_relation W
  have hst : ovY W 1 * ovY W (-1) = 1 := ovY_mul_neg W 1
  simp only [vY, map_mul, map_pow, map_add, map_sub, map_one, AlgHom.commutes, resY_xp',
    resY_zY]
  set r := AdjoinRoot.root (ovPoly W)
  set s := ovY W (-1)
  set t := ovY W 1
  linear_combination -(s ^ 3 * hr) -
    (algebraMap k _ W.a₁ * r * s ^ 2 + algebraMap k _ W.a₃ * s ^ 2 + s * (t * s + 1)) * hst

lemma zeroSectionHom_xp : zeroSectionHom W (xp W) = 0 := by
  simp [zeroSectionHom, xp]

lemma zeroSectionHom_zY : zeroSectionHom W (zY W) = 0 := by
  simp [zeroSectionHom, zY]

lemma xp_mem_IO : xp W ∈ IO W := zeroSectionHom_xp W

lemma zY_mem_IO : zY W ∈ IO W := zeroSectionHom_zY W

lemma yBasis_mem_span (n : ℕ) (i : Fin 3) (h : (n, i) ≠ (0, 0)) :
    yBasis W (n, i) ∈ Ideal.span {xp W, zY W} := by
  rw [yBasis_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hi : (i : ℕ) ≠ 0 := fun h0 => h (by simp [Fin.ext_iff, h0])
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [hj, pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_insert _ _)))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    rw [pow_succ, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- **`I_O = (x', z)`.** -/
theorem IO_eq_span : IO W = Ideal.span {xp W, zY W} := by
  refine le_antisymm (fun g hg => ?_) ?_
  · have h0 : (yBasis W).repr g (0, 0) = 0 := by
      rw [← zeroSectionHom_eq_repr]; exact hg
    rw [← (yBasis W).linearCombination_repr g, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Ideal.sum_mem _ fun p hp => ?_
    have hp0 : p ≠ (0, 0) := by
      rintro rfl; exact (Finsupp.mem_support_iff.mp hp) h0
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (yBasis_mem_span W p.1 p.2 hp0)
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact xp_mem_IO W
    · exact zY_mem_IO W

lemma vY_sub_one_mem : vY W - 1 ∈ IO W := by
  rw [IO_eq_span]
  have hx : xp W ∈ Ideal.span {xp W, zY W} := Ideal.subset_span (Set.mem_insert _ _)
  have hz : zY W ∈ Ideal.span {xp W, zY W} := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have : vY W - 1 = algebraMap k _ W.a₁ * xp W + algebraMap k _ W.a₃ * zY W -
      (algebraMap k _ W.a₂ * xp W) * xp W - (algebraMap k _ W.a₄ * zY W) * xp W -
      (algebraMap k _ W.a₆ * zY W) * zY W := by simp only [vY]; ring
  rw [this]
  refine sub_mem (sub_mem (sub_mem (add_mem ?_ ?_) ?_) ?_) ?_ <;>
    first
    | exact Ideal.mul_mem_left _ _ hx
    | exact Ideal.mul_mem_left _ _ hz

lemma zeroSectionHom_vY : zeroSectionHom W (vY W) = 1 := by
  have := vY_sub_one_mem W
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
  exact this

/-- **`D(v), D(x'), D(z)` cover `D₊(Y)`.** -/
theorem span_v_xp_zY : Ideal.span {vY W, xp W, zY W} = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h1 : vY W ∈ Ideal.span {vY W, xp W, zY W} := Ideal.subset_span (by simp)
  have h2 : vY W - 1 ∈ Ideal.span {vY W, xp W, zY W} := by
    have := vY_sub_one_mem W
    rw [IO_eq_span] at this
    exact Ideal.span_mono (by intro x hx; simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢; tauto) this
  have := sub_mem h1 h2
  rwa [sub_sub_cancel] at this

/-! ### The Cartier property of `O` -/

lemma resY_vY : resY W (vY W) = ovY W 1 * ovBasis W (-1, 1) ^ 3 := by
  have h := congrArg (resY W) (zY_mul_vY W)
  rw [map_mul, map_pow, resY_zY, resY_xp] at h
  have : ovY W 1 * ovY W (-1) = 1 := ovY_mul_neg W 1
  calc resY W (vY W) = ovY W 1 * (ovY W (-1) * resY W (vY W)) := by
        rw [← mul_assoc, this, one_mul]
    _ = _ := by rw [h]

/-- An operator shifting weights with leading coefficient one is injective. -/
lemma Shifts.injective {T : OvRing W →ₗ[k] OvRing W} {s : ℤ} (hT : Shifts W T s) :
    Function.Injective T := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro b hb
  obtain ⟨w₀, hw₀⟩ := exists_mem_Fil W b
  have step : ∀ w, b ∈ Fil W w → b ∈ Fil W (w - 1) := by
    intro w hw
    refine mem_Fil_pred hw ?_
    rw [← hT.lc_eq hw, hb, map_zero]
  have hd : ∀ d : ℕ, b ∈ Fil W (w₀ - d) := by
    intro d
    induction d with
    | zero => simpa using hw₀
    | succ d ih =>
      have := step _ ih
      rwa [show w₀ - (d : ℤ) - 1 = w₀ - ((d + 1 : ℕ) : ℤ) by push_cast; ring] at this
  refine (ovBasis W).repr.injective (Finsupp.ext fun q => ?_)
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact ArithCoh.UniversalWeierstrass.mem_Fil.mp (hd (w₀ - wt q + 1).toNat) q (by omega)

/-- **`x'` is a non-zero-divisor on `D₊(Y)`.** -/
lemma xp_mem_nonZeroDivisors : xp W ∈ nonZeroDivisors (YRing W) := by
  have key : ∀ a : YRing W, a * xp W = 0 → a = 0 := by
    intro a ha
    have hr := congrArg (resY W) ha
    rw [map_mul, map_zero, resY_xp] at hr
    apply resY_injective W
    rw [map_zero]
    apply (shifts_basis (W := W) (-1, 1)).injective
    rw [LinearMap.mulLeft_apply, map_zero, mul_comm, hr]
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun a ha => key a (by rw [mul_comm]; exact ha), fun a ha => key a ha⟩

/-- **The zero section is an effective Cartier divisor on `D₊(Y)`.** The opens `D(v)`, `D(x')`,
`D(z)` cover `D₊(Y)`. On `D(v)` the ideal `I_O` is generated by the non-zero-divisor `x'`, since
`v · I_O ⊆ (x')` and `x' ∈ I_O`. On `D(x')` and `D(z)` it is the unit ideal, since
`x', z ∈ I_O`. On `D₊(Z)` the section `O` does not occur. -/
theorem IO_cartier :
    Ideal.span {vY W, xp W, zY W} = ⊤ ∧
      (∀ g ∈ IO W, vY W * g ∈ Ideal.span {xp W}) ∧ xp W ∈ IO W ∧
      xp W ∈ nonZeroDivisors (YRing W) ∧ zY W ∈ IO W := by
  refine ⟨span_v_xp_zY W, fun g hg => ?_, xp_mem_IO W, xp_mem_nonZeroDivisors W, zY_mem_IO W⟩
  rw [IO_eq_span, Ideal.mem_span_pair] at hg
  obtain ⟨a, b, rfl⟩ := hg
  rw [Ideal.mem_span_singleton']
  refine ⟨vY W * a + b * xp W ^ 2, ?_⟩
  have := zY_mul_vY W
  linear_combination (-b) * this

/-! ### Powers of `I_O` -/

/-- **`z ∈ I_O³`**: `z` vanishes to order three at `O`. -/
theorem zY_mem_IO_pow_three : zY W ∈ IO W ^ 3 := by
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (IO W ^ 3) {vY W, xp W, zY W}
    (span_v_xp_zY W) (zY W) fun ⟨r, hr⟩ => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl
  · refine ⟨1, ?_⟩
    rw [pow_one, smul_eq_mul, mul_comm, zY_mul_vY]
    exact Ideal.pow_mem_pow (xp_mem_IO W) 3
  · refine ⟨2, ?_⟩
    rw [smul_eq_mul, show (3 : ℕ) = 2 + 1 from rfl, pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (xp_mem_IO W) 2) (zY_mem_IO W)
  · refine ⟨2, ?_⟩
    rw [smul_eq_mul, ← pow_succ]
    exact Ideal.pow_mem_pow (zY_mem_IO W) 3

lemma yBasis_mem_IO_pow (e : ℕ) (i : Fin 3) : yBasis W (e, i) ∈ IO W ^ (3 * e + (i : ℕ)) := by
  rw [yBasis_apply, map_pow, pow_add, pow_mul]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (zY_mem_IO_pow_three W) e)
    (Ideal.pow_mem_pow (xp_mem_IO W) _)

/-- **`I_O^j` is the ideal of functions vanishing to order `≥ j` at `O`.** -/
theorem mem_IO_pow_iff (j : ℕ) (g : YRing W) : g ∈ IO W ^ j ↔ resY W g ∈ Fil W (-j) := by
  refine ⟨resY_mem_Fil_of_mem_IO_pow, fun hg => ?_⟩
  rw [← (yBasis W).linearCombination_repr g, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Ideal.sum_mem _ fun p hp => ?_
  obtain ⟨e, i⟩ := p
  have hc : (yBasis W).repr g (e, i) ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hw : j ≤ 3 * e + (i : ℕ) := by
    by_contra hlt
    apply hc
    have := mem_Fil.mp hg (jY (e, i)) (by rw [wt_jY]; push_cast; omega)
    rwa [repr_resY, Finsupp.mapDomain_apply jY_injective] at this
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hw (yBasis_mem_IO_pow W e i))

/-! ### `𝒪(n·O)` as a module over `O(D₊Y)` -/

lemma algebraMap_YOv (g : YRing W) : algebraMap (YRing W) (OvRing W) g = resY W g := rfl

lemma smul_YOv (g : YRing W) (h : OvRing W) : g • h = resY W g * h := rfl

/-- **`𝒪(n·O)` on `D₊(Y)`** as a module over `O(D₊Y)`. -/
def MtwY (n : ℕ) : Submodule (YRing W) (OvRing W) where
  carrier := Mtw W n
  add_mem' := (Mtw W n).add_mem
  zero_mem' := (Mtw W n).zero_mem
  smul_mem' g h hh := by
    change resY W g * h ∈ Mtw W n
    rw [Mtw_eq_Fil] at hh ⊢
    have := mul_mem_Fil (resY_mem_Fil W g) hh
    simpa using this

variable {W} in
lemma mem_MtwY {n : ℕ} {h : OvRing W} : h ∈ MtwY W n ↔ h ∈ Fil W n := by
  change h ∈ Mtw W n ↔ _
  rw [Mtw_eq_Fil]

variable {W} in
lemma pow_mem_Fil {w : ℤ} {h : OvRing W} (hh : h ∈ Fil W w) (j : ℕ) : h ^ j ∈ Fil W (j * w) := by
  induction j with
  | zero =>
    have : (1 : OvRing W) = ovBasis W (0, 0) := by rw [ovBasis_apply, ovY_zero]; simp
    rw [pow_zero, Nat.cast_zero, zero_mul, this]
    exact basis_mem_Fil _ (by simp [wt])
  | succ j ih =>
    rw [pow_succ, show ((j + 1 : ℕ) : ℤ) * w = j * w + w by push_cast; ring]
    exact mul_mem_Fil ih hh

/-- **`I_O^j · 𝒪((n+j)·O) = 𝒪(n·O)`**. In particular `𝒪(n·O)` is invertible, and
`L(−O) = I_O · L` for `L = 𝒪((n+1)·O)`. -/
theorem IO_pow_smul_MtwY (j n : ℕ) : IO W ^ j • MtwY W (n + j) = MtwY W n := by
  refine le_antisymm ?_ (fun h hh => ?_)
  · refine Submodule.smul_le.mpr fun r hr h hh => ?_
    rw [mem_MtwY] at hh ⊢
    rw [smul_YOv]
    have := mul_mem_Fil (resY_mem_Fil_of_mem_IO_pow hr) hh
    rwa [show -(j : ℤ) + ((n + j : ℕ) : ℤ) = n by push_cast; ring] at this
  · have hF : h ∈ Fil W n := mem_MtwY.mp hh
    have hF' : h ∈ MtwY W (n + j) := mem_MtwY.mpr (Fil_mono W (by push_cast; omega) hF)
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ {vY W, xp W, zY W} (span_v_xp_zY W)
      h fun ⟨r, hr⟩ => ⟨j, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · -- `v^j h = x'^j · (y^j x'^{2j} h)`
      have hmem : ovY W 1 ^ j * ovBasis W (-1, 1) ^ (2 * j) * h ∈ MtwY W (n + j) := by
        rw [mem_MtwY]
        have h1 : ovY W 1 ^ j ∈ Fil W (j * 3) := pow_mem_Fil
          (by simpa [ovBasis_apply] using basis_mem_Fil (W := W) (1, 0) (by simp [wt])) j
        have h2 : ovBasis W (-1, 1) ^ (2 * j) ∈ Fil W ((2 * j : ℕ) * (-1)) :=
          pow_mem_Fil (basis_mem_Fil _ (by simp [wt])) _
        have := mul_mem_Fil (mul_mem_Fil h1 h2) hF
        convert this using 2
        push_cast; ring
      have e : vY W ^ j • h = xp W ^ j • (ovY W 1 ^ j * ovBasis W (-1, 1) ^ (2 * j) * h) := by
        rw [smul_YOv, smul_YOv, map_pow, map_pow, resY_vY, resY_xp]
        ring
      rw [e]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (xp_mem_IO W) j) hmem
    · exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (xp_mem_IO W) j) hF'
    · exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (zY_mem_IO W) j) hF'

/-! ### The divisor `n·O` -/

/-- The coordinates of `O_{nO}`: the coefficients of weight `0, −1, …, −(n−1)`. -/
def onoCoord (n : ℕ) : YRing W →ₗ[k] (Fin n → k) where
  toFun g j := (ovBasis W).repr (resY W g) (wtIdx (-(j : ℤ)))
  map_add' a b := by ext j; simp
  map_smul' c a := by ext j; simp

lemma ker_onoCoord (n : ℕ) : LinearMap.ker (onoCoord W n) = (IO W ^ n).restrictScalars k := by
  ext g
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_IO_pow_iff, mem_Fil]
  constructor
  · intro hg q hq
    by_cases hq0 : 0 < wt q
    · exact mem_Fil.mp (resY_mem_Fil W g) q hq0
    · have hj : (-(wt q)).toNat < n := by omega
      have := congrFun hg ⟨_, hj⟩
      simp only [onoCoord, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      rwa [Int.toNat_of_nonneg (by omega), neg_neg, wtIdx_wt] at this
  · intro hg
    funext j
    exact hg _ (by rw [wt_wtIdx]; have := j.isLt; omega)

/-- A function on `D₊(Y)` with prescribed leading monomial `x^i y^m`, `3m + 2i ≤ 0`. -/
lemma exists_resY_eq (q : ℤ × Fin 3) (hq : wt q ≤ 0) : ∃ g, resY W g = ovBasis W q :=
  mem_range_resY (basis_mem_Fil q hq)

/-- The function of weight `−j`. -/
def onoFun (j : ℕ) : YRing W :=
  (exists_resY_eq W (wtIdx (-(j : ℤ))) (by rw [wt_wtIdx]; omega)).choose

lemma resY_onoFun (j : ℕ) : resY W (onoFun W j) = ovBasis W (wtIdx (-(j : ℤ))) :=
  (exists_resY_eq W (wtIdx (-(j : ℤ))) (by rw [wt_wtIdx]; omega)).choose_spec

lemma onoCoord_onoFun (n : ℕ) (j : Fin n) : onoCoord W n (onoFun W j) = Pi.single j 1 := by
  funext i
  simp only [onoCoord, LinearMap.coe_mk, AddHom.coe_mk, resY_onoFun, Module.Basis.repr_self,
    Finsupp.single_apply, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro e
    apply h
    have := congrArg wt e
    rw [wt_wtIdx, wt_wtIdx] at this
    exact Fin.ext (by omega)

lemma onoCoord_surjective (n : ℕ) : Function.Surjective (onoCoord W n) := by
  intro c
  refine ⟨∑ j, c j • onoFun W j, ?_⟩
  rw [map_sum]
  simp only [map_smul, onoCoord_onoFun]
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- `O_{nO} ≅ kⁿ`. -/
def onoEquiv (n : ℕ) : (YRing W ⧸ IO W ^ n) ≃ₗ[k] (Fin n → k) :=
  (Submodule.Quotient.restrictScalarsEquiv k (IO W ^ n)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (ker_onoCoord W n).symm).trans
      (LinearMap.quotKerEquivOfSurjective _ (onoCoord_surjective W n)))

lemma onoEquiv_mk (n : ℕ) (g : YRing W) :
    onoEquiv W n (Ideal.Quotient.mk _ g) = onoCoord W n g := rfl

/-- The basis of `O_{nO}` by the functions of weight `0, −1, …, −(n−1)`. -/
def onoBasis (n : ℕ) : Module.Basis (Fin n) k (YRing W ⧸ IO W ^ n) := Module.Basis.ofEquivFun (onoEquiv W n)

lemma onoBasis_apply (n : ℕ) (j : Fin n) :
    onoBasis W n j = Ideal.Quotient.mk _ (onoFun W j) := by
  apply (onoEquiv W n).injective
  rw [onoEquiv_mk, onoCoord_onoFun, onoBasis, Module.Basis.coe_ofEquivFun,
    LinearEquiv.apply_symm_apply]

lemma onoBasis_repr (n : ℕ) (g : YRing W) (j : Fin n) :
    (onoBasis W n).repr (Ideal.Quotient.mk _ g) j =
      (ovBasis W).repr (resY W g) (wtIdx (-(j : ℤ))) := rfl

/-- **The divisor `n·O`**: `V(I_O^n)`, finite free of rank `n` over the base. -/
def nODiv (n : ℕ) : FiniteDivisor (k := k) (YRing W) where
  J := IO W ^ n
  d := n
  basis := onoBasis W n

/-- **`Nm_{O_{nO}/k}(u) = u(O)^n`.** -/
theorem norm_nODiv (n : ℕ) (u : YRing W) :
    Algebra.norm k (Ideal.Quotient.mk (IO W ^ n) u) = zeroSectionHom W u ^ n := by
  rw [Algebra.norm_eq_matrix_det (onoBasis W n), Matrix.det_of_lowerTriangular]
  · rw [show (fun i => Algebra.leftMulMatrix (onoBasis W n) (Ideal.Quotient.mk _ u) i i) =
        fun _ => zeroSectionHom W u from ?_]
    · simp
    funext i
    rw [Algebra.leftMulMatrix_eq_repr_mul, onoBasis_apply, ← map_mul, onoBasis_repr, map_mul,
      resY_onoFun]
    have hF := resY_mem_Fil W u
    have hE := basis_mem_Fil (W := W) (wtIdx (-(i : ℤ))) le_rfl
    rw [wt_wtIdx] at hE
    have := lc_mul hF hE
    rw [zero_add] at this
    rw [← lc_apply, this, show lc W (-(i : ℤ)) (ovBasis W (wtIdx (-(i : ℤ)))) = 1 by
        have h := lc_basis (W := W) (wtIdx (-(i : ℤ))); rwa [wt_wtIdx] at h, mul_one, lc_apply,
      show wtIdx 0 = ((0 : ℤ), (0 : Fin 3)) by
        have h := wtIdx_wt ((0 : ℤ), (0 : Fin 3)); simpa [wt] using h,
      repr_resY_zero, ← zeroSectionHom_eq_repr]
  · intro i j hij
    rw [Algebra.leftMulMatrix_eq_repr_mul, onoBasis_apply, ← map_mul, onoBasis_repr, map_mul,
      resY_onoFun]
    have hF := resY_mem_Fil W u
    have hE := basis_mem_Fil (W := W) (wtIdx (-(j : ℤ))) le_rfl
    rw [wt_wtIdx] at hE
    have := mul_mem_Fil hF hE
    rw [zero_add] at this
    refine mem_Fil.mp this _ ?_
    rw [wt_wtIdx]
    have : (i : ℕ) < j := hij
    omega

end ArithCoh.UniversalWeierstrass
