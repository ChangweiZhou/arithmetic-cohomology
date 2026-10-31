module

public import RequestProject.Jorgenson.Gluing.ConvergenceModeBlock
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# T6, `b`-component, part 1: differentiating mode-block operators in the spectral parameter

For a family `c : ℝ → (Fin 2 → Fin 2 → ℤ → ℝ)` of mode-block entries,

* `modeBlockOp_add`, `modeBlockOp_smul`: `modeBlockOp` is linear on bounded entries;
* `norm_modeBlockOp_le`: `‖modeBlockOp c‖ ≤ 4 B` for entries bounded by `B`;
* `hasSum_modeBlockOp_restrict`: for absolutely summable entries, `modeBlockOp d` is the
  operator-norm sum of its single-mode pieces;
* **`hasDerivAt_modeBlockOp`**: if on an open convex `s ∋ x` every entry is differentiable with
  derivative bounded by a summable `g n` (uniformly on `s`), and the entries are bounded at `x`,
  then `μ ↦ modeBlockOp (c μ)` is differentiable at `x` **in operator norm**, with derivative
  `modeBlockOp (c' x)`; **`deriv_modeBlockOp`**: `deriv (modeBlockOp ∘ c) x = modeBlockOp (c' x)`.

The derivative entries are then absolutely summable, so `modeBlockOp (c' x)` is nuclear with
`‖·‖₁ ≤ 2 Σᵢⱼ Σₙ |c'ᵢⱼ(n)|` (`traceNorm_modeBlockOp_le`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Set Filter Topology
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.Jorgenson.Gluing.Convergence

/-! ### Linearity -/

theorem lpMul_add {c d : ℤ → ℝ} {C D : ℝ} (hc : ∀ n, |c n| ≤ C) (hd : ∀ n, |d n| ≤ D) :
    lpMul (c + d) = lpMul c + lpMul d := by
  have hcd : ∀ n, |(c + d) n| ≤ C + D := fun n => by
    simp only [Pi.add_apply]; exact (abs_add_le _ _).trans (add_le_add (hc n) (hd n))
  ext f n
  rw [lpMul_apply hcd, ContinuousLinearMap.add_apply, lp.coeFn_add]
  simp only [Pi.add_apply]
  rw [lpMul_apply hc, lpMul_apply hd, Complex.ofReal_add, add_mul]

theorem lpMul_smul (r : ℝ) {c : ℤ → ℝ} {C : ℝ} (hc : ∀ n, |c n| ≤ C) :
    lpMul (r • c) = (r : ℂ) • lpMul c := by
  have hrc : ∀ n, |(r • c) n| ≤ |r| * C := fun n => by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hc n) (abs_nonneg _)
  ext f n
  rw [lpMul_apply hrc, ContinuousLinearMap.smul_apply, lp.coeFn_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [lpMul_apply hc, Complex.ofReal_mul]; ring

theorem realify_map_add (A A' : L2Z →L[ℂ] L2Z) :
    Realify.map (A + A') = Realify.map A + Realify.map A' := by
  ext x; rfl

theorem realify_map_smul (r : ℝ) (A : L2Z →L[ℂ] L2Z) :
    Realify.map ((r : ℂ) • A) = r • Realify.map A := by
  ext x; rfl

/-- `modeBlockOp` is additive on bounded entries. -/
theorem modeBlockOp_add {c d : Fin 2 → Fin 2 → ℤ → ℝ} {C D : ℝ} (hc : ∀ i j n, |c i j n| ≤ C)
    (hd : ∀ i j n, |d i j n| ≤ D) :
    modeBlockOp (c + d) = modeBlockOp c + modeBlockOp d := by
  have e : ∀ i j, lpMul ((c + d) i j) = lpMul (c i j) + lpMul (d i j) := fun i j =>
    lpMul_add (hc i j) (hd i j)
  ext φ : 1
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
  · simp only [modeBlockOp, e, realify_map_add, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
      WithLp.ofLp_add, WithLp.ofLp_toLp, Prod.fst_add, Prod.snd_add]
    abel

/-- `modeBlockOp` is homogeneous on bounded entries. -/
theorem modeBlockOp_smul (r : ℝ) {c : Fin 2 → Fin 2 → ℤ → ℝ} {C : ℝ}
    (hc : ∀ i j n, |c i j n| ≤ C) : modeBlockOp (r • c) = r • modeBlockOp c := by
  have e : ∀ i j, lpMul ((r • c) i j) = (r : ℂ) • lpMul (c i j) := fun i j =>
    lpMul_smul r (hc i j)
  ext φ : 1
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
  · simp only [modeBlockOp, e, realify_map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe,
      WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.ofLp_smul, WithLp.ofLp_toLp,
      Prod.smul_fst, Prod.smul_snd, smul_add]

theorem modeBlockOp_sub' {c d : Fin 2 → Fin 2 → ℤ → ℝ} {C D : ℝ} (hc : ∀ i j n, |c i j n| ≤ C)
    (hd : ∀ i j n, |d i j n| ≤ D) :
    modeBlockOp (c - d) = modeBlockOp c - modeBlockOp d := by
  have hnd : ∀ i j n, |((-1 : ℝ) • d) i j n| ≤ |(-1 : ℝ)| * D := fun i j n => by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hd i j n) (abs_nonneg _)
  rw [sub_eq_add_neg, show -d = (-1 : ℝ) • d by simp, modeBlockOp_add hc hnd,
    modeBlockOp_smul _ hd, neg_one_smul ℝ (modeBlockOp d), sub_eq_add_neg]

/-! ### The operator norm -/

theorem norm_smul_clm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℝ)
    (X : E →L[ℝ] E) : ‖r • X‖ ≤ |r| * ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [ContinuousLinearMap.smul_apply, norm_smul, mul_assoc, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (X.le_opNorm x) (abs_nonneg _)

theorem norm_realify_map_le (A : L2Z →L[ℂ] L2Z) : ‖Realify.map A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
    exact A.le_opNorm (Realify.down (X := L2Z) x)

theorem norm_block_le {ι' : CircleTraceSpace →L[ℝ] TwoCircleTraceSpace}
    {π' : TwoCircleTraceSpace →L[ℝ] CircleTraceSpace} (hι : ‖ι'‖ ≤ 1) (hπ : ‖π'‖ ≤ 1)
    {c : ℤ → ℝ} {B : ℝ} (hc : ∀ n, |c n| ≤ B) :
    ‖ι'.comp ((Realify.map (lpMul c)).comp π')‖ ≤ B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hc 0)
  have h1 := (norm_realify_map_le (lpMul c)).trans (norm_lpMul_le hc)
  calc ‖ι'.comp ((Realify.map (lpMul c)).comp π')‖
      ≤ ‖ι'‖ * (‖Realify.map (lpMul c)‖ * ‖π'‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (B * 1) := by
        gcongr
    _ = B := by ring

/-! ### Abstract mode-block functionals -/

/-- The properties of `modeBlockOp` used for differentiation: linear on bounded entries, with
`‖Φ c‖ ≤ 4 B` for entries bounded by `B`. -/
structure ModeBlockLinear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : (Fin 2 → Fin 2 → ℤ → ℝ) → F) : Prop where
  add : ∀ {c d : Fin 2 → Fin 2 → ℤ → ℝ} {C D : ℝ}, (∀ i j n, |c i j n| ≤ C) →
    (∀ i j n, |d i j n| ≤ D) → Φ (c + d) = Φ c + Φ d
  smul : ∀ (r : ℝ) {c : Fin 2 → Fin 2 → ℤ → ℝ} {C : ℝ}, (∀ i j n, |c i j n| ≤ C) →
    Φ (r • c) = r • Φ c
  norm_le : ∀ {c : Fin 2 → Fin 2 → ℤ → ℝ} {B : ℝ}, (∀ i j n, |c i j n| ≤ B) → ‖Φ c‖ ≤ 4 * B

/-- Restriction of the entries to the modes in `S`. -/
def modeRestrict (S : Finset ℤ) (d : Fin 2 → Fin 2 → ℤ → ℝ) : Fin 2 → Fin 2 → ℤ → ℝ :=
  fun i j n => if n ∈ S then d i j n else 0

theorem abs_modeRestrict_le (S : Finset ℤ) (d : Fin 2 → Fin 2 → ℤ → ℝ) (i j : Fin 2) (n : ℤ) :
    |modeRestrict S d i j n| ≤ |d i j n| := by
  unfold modeRestrict; split_ifs <;> simp

theorem modeRestrict_insert {a : ℤ} {S : Finset ℤ} (ha : a ∉ S) (d : Fin 2 → Fin 2 → ℤ → ℝ) :
    modeRestrict (insert a S) d = modeRestrict {a} d + modeRestrict S d := by
  funext i j n
  simp only [modeRestrict, Finset.mem_insert, Finset.mem_singleton, Pi.add_apply]
  by_cases h1 : n = a
  · subst h1; simp [ha]
  · simp [h1]

/-- The indicator entries of mode `n`, block position `(i, j)`. -/
def modeDelta (i j : Fin 2) (n : ℤ) : Fin 2 → Fin 2 → ℤ → ℝ :=
  fun i' j' k => if i' = i ∧ j' = j ∧ k = n then 1 else 0

theorem abs_modeDelta_le (i j : Fin 2) (n : ℤ) (i' j' : Fin 2) (k : ℤ) :
    |modeDelta i j n i' j' k| ≤ 1 := by
  unfold modeDelta; split_ifs <;> simp

theorem modeRestrict_single_eq (d : Fin 2 → Fin 2 → ℤ → ℝ) (n : ℤ) :
    modeRestrict {n} d = (d 0 0 n • modeDelta 0 0 n + d 0 1 n • modeDelta 0 1 n) +
      (d 1 0 n • modeDelta 1 0 n + d 1 1 n • modeDelta 1 1 n) := by
  funext i j k
  simp only [modeRestrict, modeDelta, Finset.mem_singleton, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;> by_cases hk : k = n <;> simp [hk]

namespace ModeBlockLinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Φ : (Fin 2 → Fin 2 → ℤ → ℝ) → F}

theorem sub (hΦ : ModeBlockLinear Φ) {c d : Fin 2 → Fin 2 → ℤ → ℝ} {C D : ℝ}
    (hc : ∀ i j n, |c i j n| ≤ C) (hd : ∀ i j n, |d i j n| ≤ D) : Φ (c - d) = Φ c - Φ d := by
  have hnd : ∀ i j n, |((-1 : ℝ) • d) i j n| ≤ |(-1 : ℝ)| * D := fun i j n => by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hd i j n) (abs_nonneg _)
  rw [sub_eq_add_neg, show -d = (-1 : ℝ) • d by simp, hΦ.add hc hnd, hΦ.smul _ hd]
  simp [sub_eq_add_neg]

theorem zero (hΦ : ModeBlockLinear Φ) : Φ 0 = 0 := by
  have h := hΦ.smul (0 : ℝ) (c := 0) (C := 0) (fun i j n => by simp)
  simpa using h

theorem sum_restrict (hΦ : ModeBlockLinear Φ) {d : Fin 2 → Fin 2 → ℤ → ℝ} {B : ℝ}
    (hd : ∀ i j n, |d i j n| ≤ B) (S : Finset ℤ) :
    ∑ n ∈ S, Φ (modeRestrict {n} d) = Φ (modeRestrict S d) := by
  induction S using Finset.induction_on with
  | empty =>
    have : modeRestrict ∅ d = 0 := by funext i j n; simp [modeRestrict]
    rw [Finset.sum_empty, this, hΦ.zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, ih, modeRestrict_insert ha,
      hΦ.add (fun i j n => (abs_modeRestrict_le _ d i j n).trans (hd i j n))
        (fun i j n => (abs_modeRestrict_le _ d i j n).trans (hd i j n))]

/-- **The single-mode decomposition** for absolutely summable entries, in norm. -/
theorem hasSum_restrict (hΦ : ModeBlockLinear Φ) {d : Fin 2 → Fin 2 → ℤ → ℝ}
    (hd : ∀ i j, Summable fun n => |d i j n|) :
    HasSum (fun n => Φ (modeRestrict {n} d)) (Φ d) := by
  set B : ℝ := ∑ i, ∑ j, ∑' k, |d i j k|
  have hdB : ∀ i j n, |d i j n| ≤ B := fun i j n =>
    (abs_le_tsum_of_summable (hd i j) n).trans
      ((Finset.single_le_sum (f := fun j' => ∑' k, |d i j' k|)
        (fun _ _ => tsum_nonneg fun _ => abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' => ∑ j', ∑' k, |d i' j' k|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => abs_nonneg _)
          (Finset.mem_univ i)))
  set t : Finset ℤ → ℝ := fun S => ∑ i, ∑ j, ∑' k : {x // x ∉ S}, |d i j k|
  have ht : Tendsto t atTop (𝓝 0) := by
    have h : Tendsto t atTop (𝓝 (∑ i : Fin 2, ∑ j : Fin 2, (0 : ℝ))) :=
      tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
        tendsto_tsum_compl_atTop_zero (fun k => |d i j k|)
    simpa using h
  have hcompl : ∀ S : Finset ℤ, ∀ i j n, |(d - modeRestrict S d) i j n| ≤ t S := by
    intro S i j n
    simp only [Pi.sub_apply, modeRestrict]
    split_ifs with hn
    · simp only [sub_self, abs_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        tsum_nonneg fun _ => abs_nonneg _
    · rw [sub_zero]
      have h1 : |d i j n| ≤ ∑' k : {x // x ∉ S}, |d i j k| :=
        ((hd i j).subtype _).le_tsum ⟨n, hn⟩ (fun _ _ => abs_nonneg _)
      refine h1.trans ?_
      refine (Finset.single_le_sum (f := fun j' => ∑' k : {x // x ∉ S}, |d i j' k|)
        (fun _ _ => tsum_nonneg fun _ => abs_nonneg _) (Finset.mem_univ j)).trans ?_
      exact Finset.single_le_sum (f := fun i' => ∑ j', ∑' k : {x // x ∉ S}, |d i' j' k|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => abs_nonneg _)
          (Finset.mem_univ i)
  show Tendsto (fun S : Finset ℤ => ∑ n ∈ S, Φ (modeRestrict {n} d)) atTop (𝓝 (Φ d))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h4 : Tendsto (fun S => 4 * t S) atTop (𝓝 0) := by
    have := ht.const_mul 4; rwa [mul_zero] at this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun S => ?_) h4
  rw [hΦ.sum_restrict hdB, norm_sub_rev,
    ← hΦ.sub hdB (fun i j n => (abs_modeRestrict_le _ d i j n).trans (hdB i j n))]
  exact hΦ.norm_le (hcompl S)

/-- `Φ (modeRestrict {n} d) = Σᵢⱼ dᵢⱼ(n) Φ(δᵢⱼₙ)`. -/
theorem restrict_single (hΦ : ModeBlockLinear Φ) (d : Fin 2 → Fin 2 → ℤ → ℝ) (n : ℤ) :
    Φ (modeRestrict {n} d) = ∑ i, ∑ j, d i j n • Φ (modeDelta i j n) := by
  have hb : ∀ (a : ℝ) (i j : Fin 2), ∀ i' j' k, |(a • modeDelta i j n) i' j' k| ≤ |a| := by
    intro a i j i' j' k
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_modeDelta_le _ _ _ _ _ _)
  have hb2 : ∀ (a b : ℝ) (i j i₂ j₂ : Fin 2), ∀ i' j' k,
      |(a • modeDelta i j n + b • modeDelta i₂ j₂ n) i' j' k| ≤ |a| + |b| := by
    intro a b i j i₂ j₂ i' j' k
    simp only [Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (hb a i j i' j' k) (hb b i₂ j₂ i' j' k))
  rw [modeRestrict_single_eq, hΦ.add (hb2 _ _ _ _ _ _) (hb2 _ _ _ _ _ _),
    hΦ.add (hb _ _ _) (hb _ _ _), hΦ.add (hb _ _ _) (hb _ _ _),
    hΦ.smul _ (abs_modeDelta_le 0 0 n), hΦ.smul _ (abs_modeDelta_le 0 1 n),
    hΦ.smul _ (abs_modeDelta_le 1 0 n), hΦ.smul _ (abs_modeDelta_le 1 1 n)]
  simp only [Fin.sum_univ_two]

theorem norm_single_le (hΦ : ModeBlockLinear Φ) {e : Fin 2 → Fin 2 → ℤ → ℝ} {n : ℤ} {G : ℝ}
    (he : ∀ i j, |e i j n| ≤ G) : ‖∑ i, ∑ j, e i j n • Φ (modeDelta i j n)‖ ≤ 16 * G := by
  have h1 : ∀ i j, ‖e i j n • Φ (modeDelta i j n)‖ ≤ 4 * G := fun i j => by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    have := hΦ.norm_le (abs_modeDelta_le i j n)
    exact mul_le_mul (by linarith) (he i j) (abs_nonneg _) (by norm_num)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => norm_sum_le _ _).trans ?_
  calc ∑ i, ∑ j, ‖e i j n • Φ (modeDelta i j n)‖ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, 4 * G :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = 16 * G := by simp; ring

variable [CompleteSpace F]

/-- **Differentiation of a mode-block family.** On an open convex set `s ∋ x`, let every entry
`μ ↦ c μ i j n` have derivative `c' μ i j n` with `|c' μ i j n| ≤ g n` for all `μ ∈ s`, `g`
summable, and let the entries be bounded at `x`. Then
`HasDerivAt (fun μ => Φ (c μ)) (Φ (c' x)) x`. -/
theorem hasDerivAt (hΦ : ModeBlockLinear Φ) {c c' : ℝ → Fin 2 → Fin 2 → ℤ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hsc : Convex ℝ s) {x : ℝ} (hx : x ∈ s) {C : ℝ}
    (hcx : ∀ i j n, |c x i j n| ≤ C)
    (hd : ∀ i j n, ∀ y ∈ s, HasDerivAt (fun z => c z i j n) (c' y i j n) y)
    {g : ℤ → ℝ} (hg : Summable g) (hg' : ∀ y ∈ s, ∀ i j n, |c' y i j n| ≤ g n) :
    HasDerivAt (fun μ => Φ (c μ)) (Φ (c' x)) x := by
  have hmv : ∀ y ∈ s, ∀ i j n, |c y i j n - c x i j n| ≤ g n * |y - x| := by
    intro y hy i j n
    have := hsc.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun z => c z i j n)
      (f' := fun z => c' z i j n) (fun z hz => (hd i j n z hz).hasDerivWithinAt)
      (fun z hz => by rw [Real.norm_eq_abs]; exact hg' z hz i j n) hx hy
    simpa [Real.norm_eq_abs] using this
  have hg0 : ∀ n, 0 ≤ g n := fun n => (abs_nonneg _).trans (hg' x hx 0 0 n)
  have hsumd : ∀ y ∈ s, ∀ i j, Summable fun n => |c y i j n - c x i j n| := fun y hy i j =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hmv y hy i j) (hg.mul_right _)
  have hbdy : ∀ y ∈ s, ∀ i j n, |c y i j n| ≤ C + (∑' k, g k) * |y - x| := by
    intro y hy i j n
    have h1 := hmv y hy i j n
    have h2 : g n ≤ ∑' k, g k := hg.le_tsum n fun k _ => hg0 k
    calc |c y i j n| = |c x i j n + (c y i j n - c x i j n)| := by ring_nf
      _ ≤ |c x i j n| + |c y i j n - c x i j n| := abs_add_le _ _
      _ ≤ C + (∑' k, g k) * |y - x| :=
          add_le_add (hcx i j n) (h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)))
  have hu : ∀ n y, y ∈ s → HasDerivAt
      (fun z => ∑ i, ∑ j, (c z i j n - c x i j n) • Φ (modeDelta i j n))
      (∑ i, ∑ j, c' y i j n • Φ (modeDelta i j n)) y := by
    intro n y hy
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact ((hd i j n y hy).sub_const (c x i j n)).smul_const _
  have hu' : ∀ n y, y ∈ s → ‖∑ i, ∑ j, c' y i j n • Φ (modeDelta i j n)‖ ≤ 16 * g n :=
    fun n y hy => hΦ.norm_single_le (fun i j => hg' y hy i j n)
  have hu0 : Summable fun n => ∑ i, ∑ j, (c x i j n - c x i j n) • Φ (modeDelta i j n) := by
    simp only [sub_self, zero_smul, Finset.sum_const_zero]; exact summable_zero
  have hT := hasDerivAt_tsum_of_isPreconnected (hg.mul_left 16) hs hsc.isPreconnected hu hu' hx
    hu0 hx
  have hsum_u : ∀ y ∈ s, ∑' n, ∑ i, ∑ j, (c y i j n - c x i j n) • Φ (modeDelta i j n) =
      Φ (c y) - Φ (c x) := by
    intro y hy
    have h := hΦ.hasSum_restrict (d := c y - c x) (fun i j => hsumd y hy i j)
    rw [hΦ.sub (hbdy y hy) hcx] at h
    exact (h.congr_fun fun n => (hΦ.restrict_single _ n).symm).tsum_eq
  have hsum_u' : ∑' n, ∑ i, ∑ j, c' x i j n • Φ (modeDelta i j n) = Φ (c' x) := by
    have h := hΦ.hasSum_restrict (d := c' x) (fun i j =>
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => hg' x hx i j n) hg)
    exact (h.congr_fun fun n => (hΦ.restrict_single _ n).symm).tsum_eq
  rw [hsum_u'] at hT
  have hev : (fun y => ∑' n, ∑ i, ∑ j, (c y i j n - c x i j n) • Φ (modeDelta i j n)) =ᶠ[𝓝 x]
      fun y => Φ (c y) - Φ (c x) :=
    Filter.eventually_of_mem (hs.mem_nhds hx) hsum_u
  have h2 := (hT.congr_of_eventuallyEq hev.symm).add_const (Φ (c x))
  simpa using h2

theorem deriv_eq (hΦ : ModeBlockLinear Φ) {c c' : ℝ → Fin 2 → Fin 2 → ℤ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hsc : Convex ℝ s) {x : ℝ} (hx : x ∈ s) {C : ℝ}
    (hcx : ∀ i j n, |c x i j n| ≤ C)
    (hd : ∀ i j n, ∀ y ∈ s, HasDerivAt (fun z => c z i j n) (c' y i j n) y)
    {g : ℤ → ℝ} (hg : Summable g) (hg' : ∀ y ∈ s, ∀ i j n, |c' y i j n| ≤ g n) :
    deriv (fun μ => Φ (c μ)) x = Φ (c' x) :=
  (hΦ.hasDerivAt hs hsc hx hcx hd hg hg').deriv

theorem differentiableAt (hΦ : ModeBlockLinear Φ) {c c' : ℝ → Fin 2 → Fin 2 → ℤ → ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hsc : Convex ℝ s) {x : ℝ} (hx : x ∈ s) {C : ℝ}
    (hcx : ∀ i j n, |c x i j n| ≤ C)
    (hd : ∀ i j n, ∀ y ∈ s, HasDerivAt (fun z => c z i j n) (c' y i j n) y)
    {g : ℤ → ℝ} (hg : Summable g) (hg' : ∀ y ∈ s, ∀ i j n, |c' y i j n| ≤ g n) :
    DifferentiableAt ℝ (fun μ => Φ (c μ)) x :=
  (hΦ.hasDerivAt hs hsc hx hcx hd hg hg').differentiableAt

theorem hasDerivAt_smul (hΦ : ModeBlockLinear Φ) (a : ℝ) {c c' : ℝ → Fin 2 → Fin 2 → ℤ → ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hsc : Convex ℝ s) {x : ℝ} (hx : x ∈ s) {C : ℝ}
    (hcx : ∀ i j n, |c x i j n| ≤ C)
    (hd : ∀ i j n, ∀ y ∈ s, HasDerivAt (fun z => c z i j n) (c' y i j n) y)
    {g : ℤ → ℝ} (hg : Summable g) (hg' : ∀ y ∈ s, ∀ i j n, |c' y i j n| ≤ g n) :
    HasDerivAt (fun μ => a • Φ (c μ)) (a • Φ (c' x)) x :=
  (hΦ.hasDerivAt hs hsc hx hcx hd hg hg').const_smul a

end ModeBlockLinear

theorem norm_add4_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + (c + d)‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 := norm_add_le (a + b) (c + d)
  have h2 := norm_add_le a b
  have h3 := norm_add_le c d
  linarith

/-- **`‖modeBlockOp c‖ ≤ 4 B`** for entries bounded by `B`. -/
theorem norm_modeBlockOp_le {c : Fin 2 → Fin 2 → ℤ → ℝ} {B : ℝ} (hc : ∀ i j n, |c i j n| ≤ B) :
    ‖modeBlockOp c‖ ≤ 4 * B := by
  rw [modeBlockOp_eq_sum]
  have h00 := norm_block_le norm_twoInl_le norm_twoFst_le (hc 0 0)
  have h01 := norm_block_le norm_twoInl_le norm_twoSnd_le (hc 0 1)
  have h10 := norm_block_le norm_twoInr_le norm_twoFst_le (hc 1 0)
  have h11 := norm_block_le norm_twoInr_le norm_twoSnd_le (hc 1 1)
  have := norm_add4_le (twoInl.comp ((Realify.map (lpMul (c 0 0))).comp twoFst))
    (twoInl.comp ((Realify.map (lpMul (c 0 1))).comp twoSnd))
    (twoInr.comp ((Realify.map (lpMul (c 1 0))).comp twoFst))
    (twoInr.comp ((Realify.map (lpMul (c 1 1))).comp twoSnd))
  linarith

set_option maxHeartbeats 2000000 in
theorem modeBlockLinear_modeBlockOp : ModeBlockLinear modeBlockOp := by
  refine ⟨fun hc hd => ?_, fun r _ _ hc => ?_, fun hc => norm_modeBlockOp_le hc⟩
  · exact modeBlockOp_add hc hd
  · exact modeBlockOp_smul r hc

/-- **Differentiation of `modeBlockOp` families in operator norm.** -/
theorem hasDerivAt_modeBlockOp {c c' : ℝ → Fin 2 → Fin 2 → ℤ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hsc : Convex ℝ s) {x : ℝ} (hx : x ∈ s) {C : ℝ} (hcx : ∀ i j n, |c x i j n| ≤ C)
    (hd : ∀ i j n, ∀ y ∈ s, HasDerivAt (fun z => c z i j n) (c' y i j n) y)
    {g : ℤ → ℝ} (hg : Summable g) (hg' : ∀ y ∈ s, ∀ i j n, |c' y i j n| ≤ g n) :
    HasDerivAt (fun μ => modeBlockOp (c μ)) (modeBlockOp (c' x)) x :=
  modeBlockLinear_modeBlockOp.hasDerivAt hs hsc hx hcx hd hg hg'

theorem deriv_modeBlockOp {c c' : ℝ → Fin 2 → Fin 2 → ℤ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hsc : Convex ℝ s) {x : ℝ} (hx : x ∈ s) {C : ℝ} (hcx : ∀ i j n, |c x i j n| ≤ C)
    (hd : ∀ i j n, ∀ y ∈ s, HasDerivAt (fun z => c z i j n) (c' y i j n) y)
    {g : ℤ → ℝ} (hg : Summable g) (hg' : ∀ y ∈ s, ∀ i j n, |c' y i j n| ≤ g n) :
    deriv (fun μ => modeBlockOp (c μ)) x = modeBlockOp (c' x) :=
  modeBlockLinear_modeBlockOp.deriv_eq hs hsc hx hcx hd hg hg'

/-- **Differentiation of `a • modeBlockOp` families in operator norm.** -/
theorem hasDerivAt_smul_modeBlockOp (a : ℝ) {c c' : ℝ → Fin 2 → Fin 2 → ℤ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hsc : Convex ℝ s) {x : ℝ} (hx : x ∈ s) {C : ℝ}
    (hcx : ∀ i j n, |c x i j n| ≤ C)
    (hd : ∀ i j n, ∀ y ∈ s, HasDerivAt (fun z => c z i j n) (c' y i j n) y)
    {g : ℤ → ℝ} (hg : Summable g) (hg' : ∀ y ∈ s, ∀ i j n, |c' y i j n| ≤ g n) :
    HasDerivAt (fun μ => a • modeBlockOp (c μ)) (a • modeBlockOp (c' x)) x :=
  modeBlockLinear_modeBlockOp.hasDerivAt_smul a hs hsc hx hcx hd hg hg'

/-- Nuclearity with `‖modeBlockOp c‖₁ ≤ 8 Σₙ g n` for entries dominated by a summable `g`. -/
theorem traceNorm_modeBlockOp_le_of_bound {c : Fin 2 → Fin 2 → ℤ → ℝ} {g : ℤ → ℝ}
    (hg : Summable g) (hc : ∀ i j n, |c i j n| ≤ g n) :
    IsNuclear (modeBlockOp c) ∧ traceNorm (modeBlockOp c) ≤ 8 * ∑' n, g n := by
  have hs : ∀ i j, Summable fun n => |c i j n| := fun i j =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hc i j) hg
  obtain ⟨hN, hT⟩ := traceNorm_modeBlockOp_le hs
  refine ⟨hN, hT.trans ?_⟩
  have h : ∀ i j, ∑' n, |c i j n| ≤ ∑' n, g n := fun i j =>
    Summable.tsum_le_tsum (hc i j) (hs i j) hg
  simp only [Fin.sum_univ_two]
  linarith [h 0 0, h 0 1, h 1 0, h 1 1]

end ArithCoh.Jorgenson.Gluing.Convergence
