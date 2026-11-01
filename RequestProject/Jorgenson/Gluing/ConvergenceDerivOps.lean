module

public import RequestProject.Jorgenson.Gluing.ConvergenceDerivBlock
public import RequestProject.Jorgenson.Gluing.ConvergenceDerivEntries
public import RequestProject.Jorgenson.Gluing.ConvergenceBoundsGate

/-!
# T6, `b`-component, part 3: the derivative comparison `‖N_f′ − U N_c′ U⁻¹‖₁ ≤ β(λ)`

* **`hasDerivAt_annulusDtNOp`**: `μ ↦ annulusDtNOp ½ μ L` is differentiable in operator norm
  (`L ≥ 2`, `μ > 0`), with derivative `modeBlockOp (annulusEntryDeriv μ L)`;
* **`hasDerivAt_capInnerDtN`**: for Robin data `b₁(μ), b₂(μ) ≥ 0` differentiable in `μ` on an
  open convex `s ⊆ (0, ∞)` with `|∂μ bₖ(μ, n)| ≤ D κ_ν(μ)` (`T ≥ 2`),
  `μ ↦ capInnerDtN T μ (b₁ μ) (b₂ μ)` is differentiable, with derivative
  `2π · modeBlockOp (diagBlock (capEntryDeriv …b₁…) (capEntryDeriv …b₂…))`;
* **`traceNorm_deriv_inner_sub_le`**: the inner pieces, compared through the half-cylinder
  reference (`L ≥ 8`, `T ≥ 4`):
  `‖∂μ(2π annulusDtNOp) − U (∂μ capInnerDtN) U⁻¹‖₁ ≤ derivDecay L T D λ`, where
  `derivDecay L T D λ = 16π (128 (1 + √(4λ)) e^{−L/8} e^{−√(4λ) L/4}
    + (192 + 16 D)(1 + √(4λ)) e^{−T/4} e^{−√(4λ) T/2})`;
* **`traceNorm_deriv_R_sub_conjL_le`** (the `b`-component): with the eventual splitting
  `hX : ∀ᶠ μ in 𝓝 λ, R_f(μ) − 2π annulusDtNOp ½ μ L = U (R_c(μ) − capInnerDtN T μ (b₁ μ) (b₂ μ)) U⁻¹`
  as hypothesis, `‖R_f′(λ) − U R_c′(λ) U⁻¹‖₁ ≤ derivDecay L T D λ`;
* **`pairComparison_of_gap_of_split`**: the resulting `PairComparison` (constant `K`, `M` from
  `pairComparison_of_gap`, `b = derivDecay`);
* `derivDecay_le`: `derivDecay L T D λ ≤ 16π (320 + 16 D)(1 + √(4λ)) e^{−√(4λ)}` for `L ≥ 8`,
  `T ≥ 4` (an `L, T`-uniform integrable majorant), and `tendsto_derivDecay`: `→ 0` as
  `L, T → ∞`, for each `λ`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real
open Set Filter Topology
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.Krein

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.Convergence

/-! ### The fibre inner piece -/

theorem summable_annulusDerivMajorant : Summable fun n => 9 / 2 * nsInvSq n :=
  summable_nsInvSq.mul_left _

/-- **`∂μ annulusDtNOp ½ μ L = modeBlockOp (annulusEntryDeriv μ L)`, in operator norm.** -/
theorem hasDerivAt_annulusDtNOp {μ L : ℝ} (hμ : 0 < μ) (hL : 2 ≤ L) :
    HasDerivAt (fun m => (2 * π) • annulusDtNOp (1 / 2) m L)
      ((2 * π) • modeBlockOp (annulusEntryDeriv μ L)) μ :=
  hasDerivAt_smul_modeBlockOp (2 * π) (c := fun m => annulusOpEntry (1 / 2) m L)
    (c' := fun m => annulusEntryDeriv m L) isOpen_Ioi (convex_Ioi 0) hμ
    (fun i j n => abs_annulusOpEntry_le (1 / 2) hμ (by linarith) i j n)
    (fun i j n y hy => hasDerivAt_annulusOpEntry hy (by linarith) i j n)
    summable_annulusDerivMajorant
    (fun y hy i j n => abs_annulusEntryDeriv_le hy hL i j n)

/-! ### The cap inner piece -/

theorem abs_capDiskEntry_le {μ T : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {b : ℤ → ℝ} (n : ℤ)
    (hb : 0 ≤ b n) :
    |capDiskEntry (capCutDtN T μ b) n| ≤ (6 + 5 * Real.sqrt (4 * μ)) / 4 := by
  set ν : ℝ := (n : ℝ) + 1 / 2
  set κ := collarKappa ν μ
  have hκ : 0 < κ := collarKappa_pos ν hμ
  have hκ2 : 1 / 2 ≤ κ := half_le_collarKappa n hμ.le
  have hκT : 1 / 2 ≤ κ * T := by nlinarith
  have hC := abs_capDtN_sub_le hκ hκT hb
  have hE : Real.exp (-2 * κ * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hw := traceWeight_pos ν
  have hw1 : 1 ≤ traceWeight ν := le_max_left _ _
  have hwν : |ν| ≤ traceWeight ν := le_max_right _ _
  have hk := collarKappa_le_abs_add ν hμ.le
  have hs := Real.sqrt_nonneg (4 * μ)
  have hkw : κ ≤ traceWeight ν * (1 + Real.sqrt (4 * μ)) := by nlinarith
  have hnum : |capDtN κ T (b n) - ν| ≤ traceWeight ν * (6 + 5 * Real.sqrt (4 * μ)) := by
    have h1 : |capDtN κ T (b n) - ν| ≤ |capDtN κ T (b n) - κ| + κ + |ν| := by
      have := abs_add_le (capDtN κ T (b n) - κ) (κ - ν)
      have h2 : |κ - ν| ≤ κ + |ν| := by
        refine (abs_sub _ _).trans ?_; rw [abs_of_pos hκ]
      calc |capDtN κ T (b n) - ν| = |(capDtN κ T (b n) - κ) + (κ - ν)| := by ring_nf
        _ ≤ _ := this
        _ ≤ _ := by linarith
    have h3 : |capDtN κ T (b n) - κ| ≤ 4 * κ := by
      have := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 4 * κ)
      linarith
    nlinarith
  show |1 / 4 * (capDtN κ T (b n) - ν) / traceWeight ν| ≤ _
  rw [abs_div, abs_mul, abs_of_pos hw, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
    div_le_iff₀ hw]
  nlinarith

/-- The cap entry family `μ ↦ diagBlock (capDiskEntry …b₁(μ)…) (capDiskEntry …b₂(μ)…)`. -/
def capFamily (T : ℝ) (b₁ b₂ : ℝ → ℤ → ℝ) (μ : ℝ) : Fin 2 → Fin 2 → ℤ → ℝ :=
  diagBlock (capDiskEntry (capCutDtN T μ (b₁ μ))) (capDiskEntry (capCutDtN T μ (b₂ μ)))

/-- Its derivative family. -/
def capFamilyDeriv (T : ℝ) (b₁ b₂ b₁' b₂' : ℝ → ℤ → ℝ) (μ : ℝ) : Fin 2 → Fin 2 → ℤ → ℝ :=
  diagBlock (capEntryDeriv T μ (b₁ μ) (b₁' μ)) (capEntryDeriv T μ (b₂ μ) (b₂' μ))

theorem capInnerDtN_eq (T μ : ℝ) (b₁ b₂ : ℝ → ℤ → ℝ) :
    capInnerDtN T μ (b₁ μ) (b₂ μ) = (2 * π) • modeBlockOp (capFamily T b₁ b₂ μ) := rfl

theorem diagBlock_apply (d₀ d₁ : ℤ → ℝ) (i j : Fin 2) (n : ℤ) :
    diagBlock d₀ d₁ i j n =
      if i = 0 ∧ j = 0 then d₀ n else if i = 1 ∧ j = 1 then d₁ n else 0 := by
  fin_cases i <;> fin_cases j <;> simp [diagBlock]

/-- **`∂μ capInnerDtN`, in operator norm**, for Robin data differentiable in `μ` on an open
convex `s ⊆ (0, ∞)` with `bₖ ≥ 0`, `|∂μ bₖ| ≤ D κ_ν`. -/
theorem hasDerivAt_capInnerDtN {T D : ℝ} (hT : 2 ≤ T) {s : Set ℝ} (hs : IsOpen s)
    (hsc : Convex ℝ s) (hs0 : s ⊆ Ioi 0) {x : ℝ} (hx : x ∈ s) {b₁ b₂ b₁' b₂' : ℝ → ℤ → ℝ}
    (hb₁ : ∀ y ∈ s, ∀ n, HasDerivAt (fun m => b₁ m n) (b₁' y n) y)
    (hb₂ : ∀ y ∈ s, ∀ n, HasDerivAt (fun m => b₂ m n) (b₂' y n) y)
    (hb₁0 : ∀ y ∈ s, ∀ n, 0 ≤ b₁ y n) (hb₂0 : ∀ y ∈ s, ∀ n, 0 ≤ b₂ y n)
    (hb₁' : ∀ y ∈ s, ∀ n, |b₁' y n| ≤ D * collarKappa ((n : ℝ) + 1 / 2) y)
    (hb₂' : ∀ y ∈ s, ∀ n, |b₂' y n| ≤ D * collarKappa ((n : ℝ) + 1 / 2) y) :
    HasDerivAt (fun m => capInnerDtN T m (b₁ m) (b₂ m))
      ((2 * π) • modeBlockOp (capFamilyDeriv T b₁ b₂ b₁' b₂' x)) x := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hx0 : 0 < x := hs0 hx
  set g : ℤ → ℝ := fun n => 1 / 2 * nsInvSq n + (48 + 4 * D) * nsModeTerm T 0 n with hgdef
  have hg : Summable g :=
    (summable_nsInvSq.mul_left _).add ((nsMode_sum_le hT (le_refl 0)).1.mul_left _)
  have hD : 0 ≤ D := by
    have h1 := (abs_nonneg _).trans (hb₁' x hx 0)
    have h2 := collarKappa_pos (((0 : ℤ) : ℝ) + 1 / 2) hx0
    by_contra h; push_neg at h; nlinarith
  have hg0 : ∀ n, 0 ≤ g n := fun n =>
    add_nonneg (mul_nonneg (by norm_num) (nsInvSq_nonneg n))
      (mul_nonneg (by linarith) (nsModeTerm_nonneg T (le_refl 0) n))
  refine hasDerivAt_smul_modeBlockOp (2 * π) (c := capFamily T b₁ b₂)
    (c' := capFamilyDeriv T b₁ b₂ b₁' b₂') hs hsc hx
    (C := (6 + 5 * Real.sqrt (4 * x)) / 4) ?_ ?_ hg ?_
  · intro i j n
    have hC0 : (0 : ℝ) ≤ (6 + 5 * Real.sqrt (4 * x)) / 4 := by positivity
    simp only [capFamily, diagBlock_apply]
    split_ifs
    · exact abs_capDiskEntry_le hx0 hT1 n (hb₁0 x hx n)
    · exact abs_capDiskEntry_le hx0 hT1 n (hb₂0 x hx n)
    · simpa using hC0
  · intro i j n y hy
    have hy0 : 0 < y := hs0 hy
    simp only [capFamily, capFamilyDeriv, diagBlock_apply]
    split_ifs
    · exact hasDerivAt_capDiskEntry hy0 hT0 n (hb₁ y hy n) (hb₁0 y hy n)
    · exact hasDerivAt_capDiskEntry hy0 hT0 n (hb₂ y hy n) (hb₂0 y hy n)
    · exact hasDerivAt_const _ _
  · intro y hy i j n
    have hy0 : 0 < y := hs0 hy
    simp only [capFamilyDeriv, diagBlock_apply]
    split_ifs
    · exact abs_capEntryDeriv_le hy0 hT n (hb₁0 y hy n) (hb₁' y hy n)
    · exact abs_capEntryDeriv_le hy0 hT n (hb₂0 y hy n) (hb₂' y hy n)
    · simpa using hg0 n

/-! ### The comparison of the derivatives -/

/-- The derivative entries of `U N_cap′ U⁻¹` (fibre coordinates). -/
def capFibreDeriv (T μ : ℝ) (b₁ b₂ b₁' b₂' : ℤ → ℝ) : Fin 2 → Fin 2 → ℤ → ℝ :=
  diagBlock (capEntryDeriv T μ b₂ b₂' ∘ nsReflect) (capEntryDeriv T μ b₁ b₁')

theorem conjL_deriv_capInnerDtN {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (T μ : ℝ) (b₁ b₂ b₁' b₂' : ℝ → ℤ → ℝ) :
    conjL (capFibreIso hp hq) ((2 * π) • modeBlockOp (capFamilyDeriv T b₁ b₂ b₁' b₂' μ)) =
      (2 * π) • modeBlockOp (capFibreDeriv T μ (b₁ μ) (b₂ μ) (b₁' μ) (b₂' μ)) := by
  rw [conjL_smul, capFamilyDeriv, conjL_capFibreIso_diag]; rfl

theorem halfCylEntryDeriv_diag (μ : ℝ) (i : Fin 2) (n : ℤ) :
    halfCylEntryDeriv μ i i n = 1 / 4 * (2 / collarKappa ((n : ℝ) + 1 / 2) μ) /
      traceWeight ((n : ℝ) + 1 / 2) := by
  simp [halfCylEntryDeriv]

theorem halfCylEntryDeriv_off (μ : ℝ) {i j : Fin 2} (h : i ≠ j) (n : ℤ) :
    halfCylEntryDeriv μ i j n = 0 := by
  simp [halfCylEntryDeriv, Matrix.one_apply_ne h]

/-- Per mode: `|∂μ halfCyl − U (∂μ N_cap) U⁻¹| ≤ (48 + 4D) κ e^{−κT}`. -/
theorem abs_halfCylDeriv_sub_capFibreDeriv_le {T μ D : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T)
    {b₁ b₂ b₁' b₂' : ℤ → ℝ} (hb₁0 : ∀ n, 0 ≤ b₁ n) (hb₂0 : ∀ n, 0 ≤ b₂ n)
    (hb₁' : ∀ n, |b₁' n| ≤ D * collarKappa ((n : ℝ) + 1 / 2) μ)
    (hb₂' : ∀ n, |b₂' n| ≤ D * collarKappa ((n : ℝ) + 1 / 2) μ) (i j : Fin 2) (n : ℤ) :
    |halfCylEntryDeriv μ i j n - capFibreDeriv T μ b₁ b₂ b₁' b₂' i j n| ≤
      (48 + 4 * D) * nsModeTerm T (4 * μ) n := by
  have hD : 0 ≤ D := by
    have h1 := (abs_nonneg _).trans (hb₁' 0)
    have h2 := collarKappa_pos (((0 : ℤ) : ℝ) + 1 / 2) hμ
    by_contra h; push_neg at h; nlinarith
  have h0 : 0 ≤ (48 + 4 * D) * nsModeTerm T (4 * μ) n :=
    mul_nonneg (by linarith) (nsModeTerm_nonneg T (by positivity) n)
  fin_cases i <;> fin_cases j
  · -- the reflected mode of the second cap
    simp only [Fin.zero_eta, capFibreDeriv, diagBlock, Matrix.cons_val_zero, Function.comp_apply]
    rw [halfCylEntryDeriv_diag]
    set m := nsReflect n
    have hκ : collarKappa ((n : ℝ) + 1 / 2) μ = collarKappa ((m : ℝ) + 1 / 2) μ := by
      rw [nsReflect_half, collarKappa_neg]
    have hw : traceWeight ((n : ℝ) + 1 / 2) = traceWeight ((m : ℝ) + 1 / 2) := by
      rw [nsReflect_half, traceWeight_neg]
    have hm : nsModeTerm T (4 * μ) n = nsModeTerm T (4 * μ) m := by
      simp only [nsModeTerm, nsKappa_eq_collarKappa, hκ]
    rw [hκ, hw, hm, abs_sub_comm]
    exact abs_capEntryDeriv_sub_halfCyl_le hμ hT m (hb₂0 m) (hb₂' m)
  · simp only [Fin.zero_eta, Fin.mk_one, capFibreDeriv, diagBlock]
    rw [halfCylEntryDeriv_off μ (by decide)]
    simpa using h0
  · simp only [Fin.zero_eta, Fin.mk_one, capFibreDeriv, diagBlock]
    rw [halfCylEntryDeriv_off μ (by decide)]
    simpa using h0
  · simp only [Fin.mk_one, capFibreDeriv, diagBlock, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [halfCylEntryDeriv_diag, abs_sub_comm]
    exact abs_capEntryDeriv_sub_halfCyl_le hμ hT n (hb₁0 n) (hb₁' n)

/-- The per-mode majorant of the derivative difference. -/
def derivModeBound (L T D μ : ℝ) (n : ℤ) : ℝ :=
  32 * nsModeTerm (L / 2) (4 * μ) n + (48 + 4 * D) * nsModeTerm T (4 * μ) n

theorem abs_annulusDeriv_sub_capFibreDeriv_le {L T μ D : ℝ} (hμ : 0 < μ) (hL : 2 ≤ L)
    (hT : 1 ≤ T) {b₁ b₂ b₁' b₂' : ℤ → ℝ} (hb₁0 : ∀ n, 0 ≤ b₁ n) (hb₂0 : ∀ n, 0 ≤ b₂ n)
    (hb₁' : ∀ n, |b₁' n| ≤ D * collarKappa ((n : ℝ) + 1 / 2) μ)
    (hb₂' : ∀ n, |b₂' n| ≤ D * collarKappa ((n : ℝ) + 1 / 2) μ) (i j : Fin 2) (n : ℤ) :
    |annulusEntryDeriv μ L i j n - capFibreDeriv T μ b₁ b₂ b₁' b₂' i j n| ≤
      derivModeBound L T D μ n := by
  have h1 := abs_annulusEntryDeriv_sub_halfCyl_le hμ hL i j n
  have h2 := abs_halfCylDeriv_sub_capFibreDeriv_le hμ hT hb₁0 hb₂0 hb₁' hb₂' i j n
  have := abs_add_le (annulusEntryDeriv μ L i j n - halfCylEntryDeriv μ i j n)
    (halfCylEntryDeriv μ i j n - capFibreDeriv T μ b₁ b₂ b₁' b₂' i j n)
  unfold derivModeBound
  calc |annulusEntryDeriv μ L i j n - capFibreDeriv T μ b₁ b₂ b₁' b₂' i j n|
      = |(annulusEntryDeriv μ L i j n - halfCylEntryDeriv μ i j n) +
          (halfCylEntryDeriv μ i j n - capFibreDeriv T μ b₁ b₂ b₁' b₂' i j n)| := by ring_nf
    _ ≤ _ := this
    _ ≤ _ := add_le_add h1 h2

/-- **The decay profile of the `b`-component.** -/
def derivDecay (L T D lam : ℝ) : ℝ :=
  16 * π * (128 * ((1 + Real.sqrt (4 * lam)) * Real.exp (-(L / 8)) *
      Real.exp (-(Real.sqrt (4 * lam) * L / 4))) +
    (192 + 16 * D) * ((1 + Real.sqrt (4 * lam)) * Real.exp (-(T / 4)) *
      Real.exp (-(Real.sqrt (4 * lam) * T / 2))))

theorem summable_derivModeBound {L T D μ : ℝ} (hμ : 0 ≤ μ) (hL : 4 ≤ L) (hT : 2 ≤ T) :
    Summable (derivModeBound L T D μ) :=
  ((nsMode_sum_le (by linarith : (2 : ℝ) ≤ L / 2) (by positivity : (0 : ℝ) ≤ 4 * μ)).1.mul_left
    _).add ((nsMode_sum_le hT (by positivity : (0 : ℝ) ≤ 4 * μ)).1.mul_left _)

theorem tsum_derivModeBound_le {L T D μ : ℝ} (hμ : 0 ≤ μ) (hL : 8 ≤ L) (hT : 4 ≤ T)
    (hD : 0 ≤ D) :
    8 * ∑' n, derivModeBound L T D μ n ≤ derivDecay L T D μ / (2 * π) := by
  have hA := nsMode_sum_le_decay (by linarith : (4 : ℝ) ≤ L / 2) (by positivity : (0 : ℝ) ≤ 4 * μ)
  have hB := nsMode_sum_le_decay hT (by positivity : (0 : ℝ) ≤ 4 * μ)
  have e : ∑' n, derivModeBound L T D μ n =
      32 * ∑' n, nsModeTerm (L / 2) (4 * μ) n + (48 + 4 * D) * ∑' n, nsModeTerm T (4 * μ) n := by
    unfold derivModeBound
    rw [Summable.tsum_add (hA.1.mul_left _) (hB.1.mul_left _), tsum_mul_left, tsum_mul_left]
  rw [e, derivDecay, show 16 * π * (128 * ((1 + Real.sqrt (4 * μ)) * Real.exp (-(L / 8)) *
      Real.exp (-(Real.sqrt (4 * μ) * L / 4))) + (192 + 16 * D) * ((1 + Real.sqrt (4 * μ)) *
      Real.exp (-(T / 4)) * Real.exp (-(Real.sqrt (4 * μ) * T / 2)))) / (2 * π) =
      8 * (128 * ((1 + Real.sqrt (4 * μ)) * Real.exp (-(L / 8)) *
      Real.exp (-(Real.sqrt (4 * μ) * L / 4))) + (192 + 16 * D) * ((1 + Real.sqrt (4 * μ)) *
      Real.exp (-(T / 4)) * Real.exp (-(Real.sqrt (4 * μ) * T / 2)))) by
    field_simp; ring]
  have h2 := hA.2
  rw [show L / 2 / 4 = L / 8 by ring, show Real.sqrt (4 * μ) * (L / 2) / 2 =
    Real.sqrt (4 * μ) * L / 4 by ring] at h2
  have h3 := hB.2
  have hc : 0 ≤ 48 + 4 * D := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hc]

/-- **The inner pieces' derivatives, compared in trace norm** through the half-cylinder. -/
theorem traceNorm_deriv_inner_sub_le {L T D μ : ℝ} (hμ : 0 < μ) (hL : 8 ≤ L) (hT : 4 ≤ T)
    {b₁ b₂ b₁' b₂' : ℤ → ℝ} (hb₁0 : ∀ n, 0 ≤ b₁ n) (hb₂0 : ∀ n, 0 ≤ b₂ n)
    (hb₁' : ∀ n, |b₁' n| ≤ D * collarKappa ((n : ℝ) + 1 / 2) μ)
    (hb₂' : ∀ n, |b₂' n| ≤ D * collarKappa ((n : ℝ) + 1 / 2) μ) :
    traceNorm ((2 * π) • modeBlockOp (annulusEntryDeriv μ L) -
        (2 * π) • modeBlockOp (capFibreDeriv T μ b₁ b₂ b₁' b₂')) ≤ derivDecay L T D μ := by
  have hD : 0 ≤ D := by
    have h1 := (abs_nonneg _).trans (hb₁' 0)
    have h2 := collarKappa_pos (((0 : ℤ) : ℝ) + 1 / 2) hμ
    by_contra h; push_neg at h; nlinarith
  have hbd := abs_annulusDeriv_sub_capFibreDeriv_le hμ (by linarith : (2 : ℝ) ≤ L)
    (by linarith : (1 : ℝ) ≤ T) hb₁0 hb₂0 hb₁' hb₂'
  have hsum := summable_derivModeBound (D := D) hμ.le (by linarith : (4 : ℝ) ≤ L)
    (by linarith : (2 : ℝ) ≤ T)
  have hsd : ∀ i j, Summable fun n =>
      |annulusEntryDeriv μ L i j n - capFibreDeriv T μ b₁ b₂ b₁' b₂' i j n| := fun i j =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hbd i j) hsum
  have hA : ∀ i j n, |annulusEntryDeriv μ L i j n| ≤ 9 / 2 * ∑' k, nsInvSq k := fun i j n =>
    (abs_annulusEntryDeriv_le hμ (by linarith) i j n).trans
      (mul_le_mul_of_nonneg_left (summable_nsInvSq.le_tsum n fun k _ => nsInvSq_nonneg k)
        (by norm_num))
  rw [smul_sub_smul_of_eq (2 * π) (modeBlockOp_sub hA hsd), traceNorm_smul,
    abs_of_pos Real.two_pi_pos]
  obtain ⟨-, hT8⟩ := traceNorm_modeBlockOp_le_of_bound hsum (c := fun i j =>
    annulusEntryDeriv μ L i j - capFibreDeriv T μ b₁ b₂ b₁' b₂' i j) hbd
  have hfin := tsum_derivModeBound_le (D := D) hμ.le hL hT hD
  have hpi := Real.two_pi_pos
  calc 2 * π * traceNorm (modeBlockOp fun i j => annulusEntryDeriv μ L i j -
        capFibreDeriv T μ b₁ b₂ b₁' b₂' i j)
      ≤ 2 * π * (derivDecay L T D μ / (2 * π)) :=
        mul_le_mul_of_nonneg_left (hT8.trans hfin) hpi.le
    _ = derivDecay L T D μ := by field_simp

/-! ### The `b`-component -/

section BComponent

variable {V H V' H' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

set_option maxHeartbeats 4000000 in
/-- **The `b`-component of the DtN comparison.** Let the fibre and capped DtN families split,
eventually near `λ`, into the explicit inner pieces `2π annulusDtNOp ½ μ L` and
`capInnerDtN T μ (b₁ μ) (b₂ μ)` plus `U`-conjugate outside pieces (`hX`, supplied by the
splitting), with Robin data `bₖ(μ) ≥ 0` differentiable on an open convex `s ∋ λ`, `s ⊆ (0, ∞)`,
`|∂μ bₖ| ≤ D κ_ν`. Then for `L ≥ 8`, `T ≥ 4`,
`‖R_f′(λ) − U R_c′(λ) U⁻¹‖₁ ≤ derivDecay L T D λ`. -/
theorem traceNorm_deriv_R_sub_conjL_le (Ff : ClosedForm V TwoCircleTraceSpace H)
    (Fc : ClosedForm V' TwoCircleTraceSpace H') {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1)
    (hq : ∀ n, ‖q n‖ = 1) {L T D lam : ℝ} (hL : 8 ≤ L) (hT : 4 ≤ T) {s : Set ℝ}
    (hs : IsOpen s) (hsc : Convex ℝ s) (hs0 : s ⊆ Ioi 0) (hlam : lam ∈ s)
    {b₁ b₂ b₁' b₂' : ℝ → ℤ → ℝ}
    (hb₁ : ∀ y ∈ s, ∀ n, HasDerivAt (fun m => b₁ m n) (b₁' y n) y)
    (hb₂ : ∀ y ∈ s, ∀ n, HasDerivAt (fun m => b₂ m n) (b₂' y n) y)
    (hb₁0 : ∀ y ∈ s, ∀ n, 0 ≤ b₁ y n) (hb₂0 : ∀ y ∈ s, ∀ n, 0 ≤ b₂ y n)
    (hb₁' : ∀ y ∈ s, ∀ n, |b₁' y n| ≤ D * collarKappa ((n : ℝ) + 1 / 2) y)
    (hb₂' : ∀ y ∈ s, ∀ n, |b₂' y n| ≤ D * collarKappa ((n : ℝ) + 1 / 2) y)
    (hX : ∀ᶠ μ in 𝓝 lam, Ff.R μ - (2 * π) • annulusDtNOp (1 / 2) μ L =
      conjL (capFibreIso hp hq) (Fc.R μ - capInnerDtN T μ (b₁ μ) (b₂ μ))) :
    traceNorm (deriv Ff.R lam - conjL (capFibreIso hp hq) (deriv Fc.R lam)) ≤
      derivDecay L T D lam := by
  have hlam0 : 0 < lam := hs0 hlam
  have hNf := hasDerivAt_annulusDtNOp hlam0 (by linarith : (2 : ℝ) ≤ L)
  have hNc := hasDerivAt_capInnerDtN (by linarith : (2 : ℝ) ≤ T) hs hsc hs0 hlam hb₁ hb₂ hb₁0
    hb₂0 hb₁' hb₂'
  rw [ClosedForm.deriv_R_sub_conjL_eq Ff Fc (capFibreIso hp hq)
    (Nf := fun m => (2 * π) • annulusDtNOp (1 / 2) m L)
    (Nc := fun m => capInnerDtN T m (b₁ m) (b₂ m)) hlam0 hX hNf.differentiableAt
    hNc.differentiableAt, hNf.deriv, hNc.deriv, conjL_deriv_capInnerDtN]
  exact traceNorm_deriv_inner_sub_le hlam0 hL hT (hb₁0 lam hlam) (hb₂0 lam hlam)
    (hb₁' lam hlam) (hb₂' lam hlam)

/-- **`PairComparison` from the gap constants and the DtN splitting**: `K`, `M` constant
(`pairComparison_of_gap`), `b = derivDecay L T D λ`. -/
theorem pairComparison_of_gap_of_split (Ff : ClosedForm V TwoCircleTraceSpace H)
    (Fc : ClosedForm V' TwoCircleTraceSpace H')
    {cf δf cc δc K₀ : ℝ} (hcf : 0 < cf) (hδf : 0 < δf) (hcc : 0 < cc) (hδc : 0 < δc)
    (hclf : ∀ u, cf * ‖u‖ ^ 2 ≤ Ff.q u u + ‖Ff.ι u‖ ^ 2)
    (hgapf : ∀ u, δf * ‖Ff.ι u‖ ^ 2 ≤ Ff.q u u)
    (hclc : ∀ u, cc * ‖u‖ ^ 2 ≤ Fc.q u u + ‖Fc.ι u‖ ^ 2)
    (hgapc : ∀ u, δc * ‖Fc.ι u‖ ^ 2 ≤ Fc.q u u)
    (hKf : (1 + δf) * (‖Ff.γ‖ ^ 2 + 1) / (cf * δf) ≤ K₀)
    (hKc : (1 + δc) * (‖Fc.γ‖ ^ 2 + 1) / (cc * δc) ≤ K₀)
    (hP : IsHilbertSchmidt (Ff.P 1)) {lam : ℝ} (hlam0 : 0 < lam) {a : ℝ}
    {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (ha : ‖Ff.R lam - conjL (capFibreIso hp hq) (Fc.R lam)‖ ≤ a)
    {L T D : ℝ} (hL : 8 ≤ L) (hT : 4 ≤ T) {s : Set ℝ}
    (hs : IsOpen s) (hsc : Convex ℝ s) (hs0 : s ⊆ Ioi 0) (hlam : lam ∈ s)
    {b₁ b₂ b₁' b₂' : ℝ → ℤ → ℝ}
    (hb₁ : ∀ y ∈ s, ∀ n, HasDerivAt (fun m => b₁ m n) (b₁' y n) y)
    (hb₂ : ∀ y ∈ s, ∀ n, HasDerivAt (fun m => b₂ m n) (b₂' y n) y)
    (hb₁0 : ∀ y ∈ s, ∀ n, 0 ≤ b₁ y n) (hb₂0 : ∀ y ∈ s, ∀ n, 0 ≤ b₂ y n)
    (hb₁' : ∀ y ∈ s, ∀ n, |b₁' y n| ≤ D * collarKappa ((n : ℝ) + 1 / 2) y)
    (hb₂' : ∀ y ∈ s, ∀ n, |b₂' y n| ≤ D * collarKappa ((n : ℝ) + 1 / 2) y)
    (hX : ∀ᶠ μ in 𝓝 lam, Ff.R μ - (2 * π) • annulusDtNOp (1 / 2) μ L =
      conjL (capFibreIso hp hq) (Fc.R μ - capInnerDtN T μ (b₁ μ) (b₂ μ))) :
    PairComparison Ff Fc lam hlam0 K₀ ((2 + 1 / δf) ^ 2 * hsNorm (Ff.P 1) ^ 2) a
      (derivDecay L T D lam) :=
  pairComparison_of_gap Ff Fc hcf hδf hcc hδc hclf hgapf hclc hgapc hKf hKc hP hlam0
    (capFibreIso hp hq) ha
    (traceNorm_deriv_R_sub_conjL_le Ff Fc hp hq hL hT hs hsc hs0 hlam hb₁ hb₂ hb₁0 hb₂0 hb₁'
      hb₂' hX)

end BComponent

/-! ### The decay profile -/

/-- An `L, T`-uniform majorant (`L ≥ 8`, `T ≥ 4`), integrable in `λ ∈ (0, ∞)`. -/
theorem derivDecay_le {L T D lam : ℝ} (hL : 8 ≤ L) (hT : 4 ≤ T) (hD : 0 ≤ D) :
    derivDecay L T D lam ≤
      16 * π * (320 + 16 * D) * ((1 + Real.sqrt (4 * lam)) * Real.exp (-Real.sqrt (4 * lam))) := by
  set r := Real.sqrt (4 * lam)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have e1 : Real.exp (-(L / 8)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have e2 : Real.exp (-(T / 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have e3 : Real.exp (-(r * L / 4)) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by nlinarith)
  have e4 : Real.exp (-(r * T / 2)) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by nlinarith)
  have hP : 0 ≤ 1 + r := by linarith
  have hpi := Real.pi_pos
  have k1 : (1 + r) * Real.exp (-(L / 8)) * Real.exp (-(r * L / 4)) ≤
      (1 + r) * Real.exp (-r) := by
    have := mul_le_mul e1 e3 (Real.exp_pos _).le zero_le_one
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hP
  have k2 : (1 + r) * Real.exp (-(T / 4)) * Real.exp (-(r * T / 2)) ≤
      (1 + r) * Real.exp (-r) := by
    have := mul_le_mul e2 e4 (Real.exp_pos _).le zero_le_one
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hP
  unfold derivDecay
  have hc : 0 ≤ 192 + 16 * D := by linarith
  have h16 : 0 ≤ 16 * π := by positivity
  have := add_le_add (mul_le_mul_of_nonneg_left k1 (by norm_num : (0 : ℝ) ≤ 128))
    (mul_le_mul_of_nonneg_left k2 hc)
  calc 16 * π * (128 * ((1 + r) * Real.exp (-(L / 8)) * Real.exp (-(r * L / 4))) +
        (192 + 16 * D) * ((1 + r) * Real.exp (-(T / 4)) * Real.exp (-(r * T / 2))))
      ≤ 16 * π * (128 * ((1 + r) * Real.exp (-r)) + (192 + 16 * D) * ((1 + r) * Real.exp (-r))) :=
        mul_le_mul_of_nonneg_left this h16
    _ = _ := by ring

/-- **`derivDecay → 0`** as `L, T → ∞`, for each `λ`. -/
theorem tendsto_derivDecay {Ls Ts : ℕ → ℝ} (hLs : Tendsto Ls atTop atTop)
    (hTs : Tendsto Ts atTop atTop) (D lam : ℝ) :
    Tendsto (fun m => derivDecay (Ls m) (Ts m) D lam) atTop (𝓝 0) := by
  set r := Real.sqrt (4 * lam)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hE : ∀ {f : ℕ → ℝ}, Tendsto f atTop atTop → ∀ {c : ℝ}, 0 < c →
      Tendsto (fun m => Real.exp (-(f m / c))) atTop (𝓝 0) := by
    intro f hf c hc
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (hf.atTop_div_const hc)
  have tA : Tendsto (fun m => Real.exp (-(Ls m / 8))) atTop (𝓝 0) := hE hLs (by norm_num)
  have tB : Tendsto (fun m => Real.exp (-(Ts m / 4))) atTop (𝓝 0) := hE hTs (by norm_num)
  -- squeeze each summand
  have sA : Tendsto (fun m => (1 + r) * Real.exp (-(Ls m / 8)) *
      Real.exp (-(r * Ls m / 4))) atTop (𝓝 0) := by
    have hev : ∀ᶠ m in atTop, 0 ≤ Ls m := hLs.eventually_ge_atTop 0
    refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_
      (by simpa using tA.const_mul (1 + r))
    filter_upwards [hev] with m hm
    have : Real.exp (-(r * Ls m / 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hr hm; linarith)
    have h0 : 0 ≤ (1 + r) * Real.exp (-(Ls m / 8)) := by positivity
    calc (1 + r) * Real.exp (-(Ls m / 8)) * Real.exp (-(r * Ls m / 4))
        ≤ (1 + r) * Real.exp (-(Ls m / 8)) * 1 := mul_le_mul_of_nonneg_left this h0
      _ = (1 + r) * Real.exp (-(Ls m / 8)) := mul_one _
  have sB : Tendsto (fun m => (1 + r) * Real.exp (-(Ts m / 4)) *
      Real.exp (-(r * Ts m / 2))) atTop (𝓝 0) := by
    have hev : ∀ᶠ m in atTop, 0 ≤ Ts m := hTs.eventually_ge_atTop 0
    refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_
      (by simpa using tB.const_mul (1 + r))
    filter_upwards [hev] with m hm
    have : Real.exp (-(r * Ts m / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hr hm; linarith)
    have h0 : 0 ≤ (1 + r) * Real.exp (-(Ts m / 4)) := by positivity
    calc (1 + r) * Real.exp (-(Ts m / 4)) * Real.exp (-(r * Ts m / 2))
        ≤ (1 + r) * Real.exp (-(Ts m / 4)) * 1 := mul_le_mul_of_nonneg_left this h0
      _ = (1 + r) * Real.exp (-(Ts m / 4)) := mul_one _
  have h := ((sA.const_mul 128).add (sB.const_mul (192 + 16 * D))).const_mul (16 * π)
  simp only [mul_zero, add_zero] at h
  exact h

end ArithCoh.Jorgenson.Gluing.Convergence
