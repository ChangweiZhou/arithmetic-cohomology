module

public import RequestProject.Jorgenson.Gluing.HilbertSchmidtCriteria
public import RequestProject.Jorgenson.Gluing.CollarDtNModeSpace

/-!
# The annulus part of the Poisson operator is Hilbert–Schmidt (gluing route, B6 / `hdd`)

The collar annulus piece `annulusKerClosedForm τ hL` (`CollarDtNModeSpace`) has DtN family
`R(μ) = 2π • annulusDtNOp τ μ L` (`annulusKerClosedForm_R`). Here its **Poisson mass sum**
`massSq (annulusKerClosedForm τ hL) t b = Σ_k m(E(t) b_k, E(t) b_k)` (the squared HS norm of the
annulus Poisson operator) is shown finite, with an explicit bound, in the standard Hilbert basis
`twoCircleBasis` of `TwoCircleTraceSpace`.

* `twoCircleBasis : HilbertBasis TwoIdx ℝ TwoCircleTraceSpace`, `TwoIdx = Fin 2 × ℤ × Bool`
  (circle, Fourier mode, real/imaginary part); `inner_twoVec`: `⟪b_{(i,n,r)}, φ⟫` is the real
  (`r = false`) or imaginary (`r = true`) part of the `n`-th trace coordinate of `φ` on circle `i`.
* `inner_annulusDtNOp_twoVec`: the diagonal of `annulusDtNOp τ μ L` in this basis is
  `annulusOpEntry τ μ L i i n = spinAnnulusBlock (n+τ) μ L i i / w_{n+τ}`.
* **Mode estimates**: `annulusDtN_diag_sub_le` (`κ coth κL` grows at most like `κ`; via the
  monotonicity of `x/(eˣ−1)`, `div_exp_sub_one_anti`), `collarKappa_sub_le`
  (`κ(t) − κ(s) ≤ 4(t−s)/κ(t)`), `collarKappa_ge` (`κ_ν(t) ≥ √(min 1 (4t)) w_ν`); together
  `annulusOpEntry_diag_sub_le`:
  `entry_ii(t) − entry_ii(s) ≤ (t − s)/(√(min 1 (4t)) w_{n+τ}²)` (`0 < s ≤ t`).
* `annulusDtNOp_diag_sum_le`: `Σ_k ⟪(N(t) − N(s)) b_k, b_k⟫ ≤ 4 (t−s)/√(min 1 (4t)) · Σ_n w_{n+τ}⁻²`
  (finite for `0 ≤ τ ≤ 1`, `annulus_poisson_mass_summable`).
* **`annulus_massSq_le`, `annulus_massSq_ne_top`**: the annulus Poisson operator is
  Hilbert–Schmidt, `massSq ≤ 8π/√(min 1 (4t)) · Σ_n w_{n+τ}⁻²` (variational mass bound at
  `s = t/2`).
* **Reduction of `P(λ)` to the outside** (`isHilbertSchmidt_P_iff_outside`): for a
  `KerClosedSplitting` of a surface form `F` with annulus piece `annulusKerClosedForm τ hL`,
  `P_F(t)` is HS ⟺ the outside mass sum is finite. Operator-level version without a splitting
  object (`isHilbertSchmidt_P_of_R_eq_add_annulus`): from `R(μ) = R_out(μ) + 2π N(μ)` at `μ = s, t`
  and a finite outside diagonal sum `Σ_k ⟪(R_out(t) − R_out(s)) b_k, b_k⟫`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ENNReal Real
open ContinuousLinearMap
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CollarDtN
  ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.Nuclear
  ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.HilbertSchmidt

/-! ### The standard Hilbert basis of `TwoCircleTraceSpace` -/

/-- Index of the standard basis: circle, Fourier mode, real (`false`) / imaginary (`true`). -/
abbrev TwoIdx : Type := Fin 2 × ℤ × Bool

def idxScalar (r : Bool) : ℂ := if r then Complex.I else 1

def coordOf (r : Bool) (z : ℂ) : ℝ := if r then z.im else z.re

def circleVec (n : ℤ) (c : ℂ) : CircleTraceSpace := Realify.up (lp.single 2 n c)

def twoComp (i : Fin 2) (φ : TwoCircleTraceSpace) : CircleTraceSpace :=
  if i = 0 then φ.fst else φ.snd

def twoVec (k : TwoIdx) : TwoCircleTraceSpace :=
  WithLp.toLp 2 (if k.1 = 0 then circleVec k.2.1 (idxScalar k.2.2) else 0,
    if k.1 = 0 then 0 else circleVec k.2.1 (idxScalar k.2.2))

theorem inner_circleVec (n : ℤ) (r : Bool) (x : CircleTraceSpace) :
    ⟪circleVec n (idxScalar r), x⟫_ℝ = coordOf r (Realify.down x n) := by
  rw [circleVec, Realify.inner_def, Realify.down_up, lp.inner_single_left]
  cases r <;> simp [idxScalar, coordOf]

theorem inner_twoVec (k : TwoIdx) (φ : TwoCircleTraceSpace) :
    ⟪twoVec k, φ⟫_ℝ = coordOf k.2.2 (Realify.down (twoComp k.1 φ) k.2.1) := by
  obtain ⟨i, n, r⟩ := k
  rw [inner_two]
  fin_cases i <;> simp [twoVec, twoComp, inner_circleVec]

theorem down_twoComp_twoVec (i : Fin 2) (k : TwoIdx) (m : ℤ) :
    Realify.down (twoComp i (twoVec k)) m =
      if i = k.1 ∧ m = k.2.1 then idxScalar k.2.2 else 0 := by
  obtain ⟨j, n, r⟩ := k
  fin_cases i <;> fin_cases j <;> by_cases hm : m = n <;>
    simp [twoComp, twoVec, circleVec, lp.single_apply, hm, Pi.single_apply] <;> rfl

theorem orthonormal_twoVec : Orthonormal ℝ twoVec := by
  rw [orthonormal_iff_ite]
  rintro ⟨i, n, r⟩ ⟨j, m, r'⟩
  rw [inner_twoVec, down_twoComp_twoVec]
  by_cases hij : i = j <;> by_cases hnm : n = m <;> cases r <;> cases r' <;>
    simp [hij, hnm, coordOf, idxScalar, eq_comm]


theorem eq_zero_of_inner_twoVec {φ : TwoCircleTraceSpace} (h : ∀ k, ⟪twoVec k, φ⟫_ℝ = 0) :
    φ = 0 := by
  have hc : ∀ i : Fin 2, twoComp i φ = 0 := by
    intro i
    have hz : Realify.down (twoComp i φ) = 0 := by
      ext n
      have h1 := h (i, n, false)
      have h2 := h (i, n, true)
      rw [inner_twoVec] at h1 h2
      simp only [coordOf] at h1 h2
      exact Complex.ext h1 h2
    exact hz
  have h0 := hc 0
  have h1 := hc 1
  simp only [twoComp] at h0 h1
  simp at h1
  exact WithLp.ofLp_injective 2 (Prod.ext h0 h1)

theorem orthogonal_span_twoVec : (Submodule.span ℝ (Set.range twoVec))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  exact eq_zero_of_inner_twoVec fun k =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self k)) hφ

/-- The standard Hilbert basis of `TwoCircleTraceSpace`. -/
def twoCircleBasis : HilbertBasis TwoIdx ℝ TwoCircleTraceSpace :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_twoVec orthogonal_span_twoVec

@[simp] theorem twoCircleBasis_apply (k : TwoIdx) : twoCircleBasis k = twoVec k := by
  rw [twoCircleBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem down_add (x y : CircleTraceSpace) :
    Realify.down (x + y) = Realify.down x + Realify.down y := rfl

theorem down_annulusEntryOp (τ μ L : ℝ) (hμ : 0 < μ) (hL : 0 < L) (i j : Fin 2)
    (x : CircleTraceSpace) (n : ℤ) :
    Realify.down (annulusEntryOp τ μ L i j x) n = (annulusOpEntry τ μ L i j n : ℂ) * Realify.down x n := by
  rw [annulusEntryOp, Realify.map_apply, Realify.down_up,
    lpMul_apply (abs_annulusOpEntry_le τ hμ hL i j)]

theorem inner_annulusDtNOp_twoVec (τ μ L : ℝ) (hμ : 0 < μ) (hL : 0 < L) (k : TwoIdx) :
    ⟪annulusDtNOp τ μ L (twoVec k), twoVec k⟫_ℝ = annulusOpEntry τ μ L k.1 k.1 k.2.1 := by
  rw [real_inner_comm, inner_twoVec]
  obtain ⟨i, n, r⟩ := k
  have e0 := down_twoComp_twoVec 0 (i, n, r) n
  have e1 := down_twoComp_twoVec 1 (i, n, r) n
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals cases r <;>
    simp only [twoComp, Fin.isValue, annulusDtNOp_fst, annulusDtNOp_snd, if_pos,
      show (1 : Fin 2) ≠ 0 by decide, if_false] <;>
    simp [twoComp] at e0 e1 <;>
    rw [down_add, lp.coeFn_add, Pi.add_apply, down_annulusEntryOp τ μ L hμ hL,
      down_annulusEntryOp τ μ L hμ hL, e0, e1] <;>
    simp [coordOf, idxScalar]


/-! ### Mode estimates -/

theorem div_exp_sub_one_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    y / (Real.exp y - 1) ≤ x / (Real.exp x - 1) := by
  have hy : 0 < y := hx.trans_le hxy
  have h := convexOn_exp.secant_mono (a := 0) (x := x) (y := y) (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ _) hx.ne' hy.ne' hxy
  simp only [Real.exp_zero, sub_zero] at h
  have ex : 0 < Real.exp x - 1 := by linarith [Real.add_one_lt_exp hx.ne']
  have ey : 0 < Real.exp y - 1 := by linarith [Real.add_one_lt_exp hy.ne']
  rw [div_le_div_iff₀ hx hy] at h
  rw [div_le_div_iff₀ ey ex]
  linarith

/-- The diagonal entry of `annulusDtN`. -/
theorem annulusDtN_diag_eq {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
    κ * (1 + Real.exp (-2 * κ * L)) / (1 - Real.exp (-2 * κ * L)) =
      κ + 1 / L * ((2 * κ * L) / (Real.exp (2 * κ * L) - 1)) := by
  have hx : 0 < 2 * κ * L := by positivity
  have e1 : 0 < Real.exp (2 * κ * L) - 1 := by linarith [Real.add_one_lt_exp hx.ne']
  have hE : Real.exp (-2 * κ * L) = (Real.exp (2 * κ * L))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have hpos := Real.exp_pos (2 * κ * L)
  have e2 : 1 - (Real.exp (2 * κ * L))⁻¹ ≠ 0 := by
    have : (Real.exp (2 * κ * L))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  rw [hE, div_eq_iff e2]
  have e3 : Real.exp (2 * κ * L) - 1 ≠ 0 := e1.ne'
  generalize Real.exp (2 * κ * L) = X at e3 hpos ⊢
  have hX : X ≠ 0 := hpos.ne'
  have hL' : L ≠ 0 := hL.ne'
  rw [show X⁻¹ = 1 / X from (one_div X).symm]
  rw [show κ * (1 + 1 / X) = κ * (X + 1) / X by field_simp,
    show (κ + 1 / L * (2 * κ * L / (X - 1))) * (1 - 1 / X) = (κ * (X - 1) + 2 * κ) / X by
      field_simp]
  congr 1; ring

/-- **The diagonal entry of `annulusDtN` grows at most like `κ`**:
`D(κ₁) − D(κ₂) ≤ κ₁ − κ₂` for `0 < κ₂ ≤ κ₁`. -/
theorem annulusDtN_diag_sub_le {κ₁ κ₂ L : ℝ} (h₂ : 0 < κ₂) (h₁₂ : κ₂ ≤ κ₁) (hL : 0 < L) :
    κ₁ * (1 + Real.exp (-2 * κ₁ * L)) / (1 - Real.exp (-2 * κ₁ * L)) -
      κ₂ * (1 + Real.exp (-2 * κ₂ * L)) / (1 - Real.exp (-2 * κ₂ * L)) ≤ κ₁ - κ₂ := by
  rw [annulusDtN_diag_eq (h₂.trans_le h₁₂) hL, annulusDtN_diag_eq h₂ hL]
  have := div_exp_sub_one_anti (x := 2 * κ₂ * L) (y := 2 * κ₁ * L) (by positivity)
    (by nlinarith)
  have hl : 0 < 1 / L := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hl.le]

theorem annulusDtN_diag (κ L : ℝ) (i : Fin 2) :
    annulusDtN κ L i i = κ * (1 + Real.exp (-2 * κ * L)) / (1 - Real.exp (-2 * κ * L)) := by
  fin_cases i <;> simp [annulusDtN]

theorem collarKappa_sub_le (ν : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    collarKappa ν t - collarKappa ν s ≤ 4 * (t - s) / collarKappa ν t := by
  have ht := hs.trans_le hst
  have k1 := collarKappa_pos ν ht
  have k2 := collarKappa_pos ν hs
  have q1 := collarKappa_sq ν ht.le
  have q2 := collarKappa_sq ν hs.le
  rw [le_div_iff₀ k1]
  nlinarith

theorem collarKappa_mono (ν : ℝ) {s t : ℝ} (hst : s ≤ t) :
    collarKappa ν s ≤ collarKappa ν t :=
  Real.sqrt_le_sqrt (by linarith)

/-- `κ_ν(t) ≥ √(min 1 (4t)) · w_ν`. -/
theorem collarKappa_ge (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.sqrt (min 1 (4 * t)) * traceWeight ν ≤ collarKappa ν t := by
  have hw := traceWeight_pos ν
  rw [show Real.sqrt (min 1 (4 * t)) * traceWeight ν =
      Real.sqrt (min 1 (4 * t) * traceWeight ν ^ 2) by
    rw [Real.sqrt_mul (le_min zero_le_one (by linarith)), Real.sqrt_sq hw.le]]
  refine Real.sqrt_le_sqrt ?_
  unfold traceWeight
  rcases le_total 1 |ν| with h | h
  · rw [max_eq_right h, sq_abs]
    have := min_le_left 1 (4 * t)
    nlinarith [sq_nonneg ν]
  · rw [max_eq_left h]
    have := min_le_right 1 (4 * t)
    nlinarith [sq_nonneg ν]

theorem annulusOpEntry_diag_sub_le (τ : ℝ) {s t L : ℝ} (hs : 0 < s) (hst : s ≤ t) (hL : 0 < L)
    (i : Fin 2) (n : ℤ) :
    annulusOpEntry τ t L i i n - annulusOpEntry τ s L i i n ≤
      (t - s) / (Real.sqrt (min 1 (4 * t)) * traceWeight ((n : ℝ) + τ) ^ 2) := by
  have ht := hs.trans_le hst
  set ν : ℝ := (n : ℝ) + τ
  have hw := traceWeight_pos ν
  have k1 := collarKappa_pos ν ht
  have k2 := collarKappa_pos ν hs
  have hD := annulusDtN_diag_sub_le k2 (collarKappa_mono ν hst) hL
  have hk := collarKappa_sub_le ν hs hst
  have hc := collarKappa_ge ν ht
  have hc0 : 0 < Real.sqrt (min 1 (4 * t)) := Real.sqrt_pos.2 (lt_min one_pos (by linarith))
  simp only [annulusOpEntry, spinAnnulusBlock_apply, annulusDtN_diag]
  change _ / traceWeight ν - _ / traceWeight ν ≤ _
  rw [← sub_div, div_le_div_iff₀ hw (by positivity)]
  -- LHS numerator: ¼ (D(κ_t) − D(κ_s))
  have hnum : 1 / 4 * (collarKappa ν t * (1 + Real.exp (-2 * collarKappa ν t * L)) /
        (1 - Real.exp (-2 * collarKappa ν t * L))) + ν / 4 * (!![1, 0; 0, -1] : Matrix _ _ ℝ) i i -
      (1 / 4 * (collarKappa ν s * (1 + Real.exp (-2 * collarKappa ν s * L)) /
        (1 - Real.exp (-2 * collarKappa ν s * L))) + ν / 4 * (!![1, 0; 0, -1] : Matrix _ _ ℝ) i i)
      ≤ (t - s) / collarKappa ν t := by
    have : 4 * (t - s) / collarKappa ν t = 4 * ((t - s) / collarKappa ν t) := by ring
    linarith
  have hts : 0 ≤ t - s := by linarith
  -- `(t − s)/κ_t · c w² ≤ (t − s) w`
  have h2 : (t - s) / collarKappa ν t * (Real.sqrt (min 1 (4 * t)) * traceWeight ν ^ 2) ≤
      (t - s) * traceWeight ν := by
    rw [div_mul_eq_mul_div, div_le_iff₀ k1]
    have : Real.sqrt (min 1 (4 * t)) * traceWeight ν * traceWeight ν ≤
        collarKappa ν t * traceWeight ν := mul_le_mul_of_nonneg_right hc hw.le
    nlinarith [mul_le_mul_of_nonneg_left this hts]
  calc _ ≤ (t - s) / collarKappa ν t * (Real.sqrt (min 1 (4 * t)) * traceWeight ν ^ 2) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
    _ ≤ _ := h2


/-! ### Summing over the basis -/

theorem tsum_twoIdx (F : ℤ → ℝ≥0∞) : ∑' k : TwoIdx, F k.2.1 = 4 * ∑' n, F n := by
  rw [ENNReal.tsum_prod (f := fun (_ : Fin 2) (q : ℤ × Bool) => F q.1),
    ENNReal.tsum_prod (f := fun (n : ℤ) (_ : Bool) => F n)]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  rw [ENNReal.tsum_mul_left, ← mul_assoc]
  norm_num

/-! ### The annulus diagonal sums and the annulus mass sum -/

theorem inner_annulusDtNOp_sub_twoVec (τ : ℝ) {s t L : ℝ} (hs : 0 < s) (ht : 0 < t) (hL : 0 < L)
    (k : TwoIdx) :
    ⟪(annulusDtNOp τ t L - annulusDtNOp τ s L) (twoVec k), twoVec k⟫_ℝ =
      annulusOpEntry τ t L k.1 k.1 k.2.1 - annulusOpEntry τ s L k.1 k.1 k.2.1 := by
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, inner_annulusDtNOp_twoVec τ t L ht hL,
    inner_annulusDtNOp_twoVec τ s L hs hL]

/-- **Explicit annulus diagonal sum** of `N(t) − N(s)`, `N = annulusDtNOp`. -/
theorem annulusDtNOp_diag_sum_le (τ : ℝ) {s t L : ℝ} (hs : 0 < s) (hst : s ≤ t) (hL : 0 < L) :
    ∑' k, ENNReal.ofReal ⟪(annulusDtNOp τ t L - annulusDtNOp τ s L) (twoCircleBasis k),
        twoCircleBasis k⟫_ℝ ≤
      4 * ∑' n : ℤ, ENNReal.ofReal
        ((t - s) / (Real.sqrt (min 1 (4 * t)) * traceWeight ((n : ℝ) + τ) ^ 2)) := by
  rw [← tsum_twoIdx]
  refine ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_
  rw [twoCircleBasis_apply, inner_annulusDtNOp_sub_twoVec τ hs (hs.trans_le hst) hL]
  exact annulusOpEntry_diag_sub_le τ hs hst hL k.1 k.2.1

theorem tsum_annulus_bound_ne_top {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (c : ℝ) :
    ∑' n : ℤ, ENNReal.ofReal (c / traceWeight ((n : ℝ) + τ) ^ 2) ≠ ⊤ := by
  have hsum := (annulus_poisson_mass_summable τ hτ0 hτ1).mul_left |c|
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' n : ℤ,
      |c| * (1 / (traceWeight ((n : ℝ) + τ) * traceWeight ((n : ℝ) + τ)))))
    ENNReal.ofReal_ne_top ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by
    have := traceWeight_pos ((n : ℝ) + τ); positivity) hsum]
  refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
  have hw := traceWeight_pos ((n : ℝ) + τ)
  rw [sq, mul_one_div]
  exact div_le_div_of_nonneg_right (le_abs_self c) (by positivity)

theorem annulusDtNOp_diag_sum_ne_top {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {s t L : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hL : 0 < L) :
    ∑' k, ENNReal.ofReal ⟪(annulusDtNOp τ t L - annulusDtNOp τ s L) (twoCircleBasis k),
        twoCircleBasis k⟫_ℝ ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) ?_)
    (annulusDtNOp_diag_sum_le τ hs hst hL)
  have := tsum_annulus_bound_ne_top hτ0 hτ1 ((t - s) / Real.sqrt (min 1 (4 * t)))
  convert this using 3 with n
  rw [div_div]

theorem annulus_R_sub (τ : ℝ) {L : ℝ} (hL : 0 < L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (annulusKerClosedForm τ hL).R t - (annulusKerClosedForm τ hL).R s =
      (2 * π) • annulusDtNOp τ t L - (2 * π) • annulusDtNOp τ s L := by
  rw [annulusKerClosedForm_R τ hL ht, annulusKerClosedForm_R τ hL hs]

/-- **Explicit bound for the annulus Poisson mass sum** (squared HS norm of the annulus Poisson
operator at `t > 0`): `≤ 8 π / √(min 1 (4t)) · Σ_n w_{n+τ}⁻²`. -/
theorem annulus_massSq_le (τ : ℝ) {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : 0 < t) :
    massSq (annulusKerClosedForm τ hL) t twoCircleBasis ≤
      ENNReal.ofReal (8 * π) * ∑' n : ℤ, ENNReal.ofReal
        (1 / (Real.sqrt (min 1 (4 * t)) * traceWeight ((n : ℝ) + τ) ^ 2)) := by
  have hs : 0 < t / 2 := half_pos ht
  have hst : t / 2 < t := half_lt_self ht
  refine ((annulusKerClosedForm τ hL).massSq_le_diag hs hst twoCircleBasis).trans ?_
  rw [annulus_R_sub τ hL hs ht]
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have e1 : ∀ k, ENNReal.ofReal ⟪((2 * π) • annulusDtNOp τ t L - (2 * π) • annulusDtNOp τ (t / 2) L)
      (twoCircleBasis k), twoCircleBasis k⟫_ℝ = ENNReal.ofReal (2 * π) *
      ENNReal.ofReal ⟪(annulusDtNOp τ t L - annulusDtNOp τ (t / 2) L) (twoCircleBasis k),
        twoCircleBasis k⟫_ℝ := fun k => by
    rw [← ENNReal.ofReal_mul hpi]
    congr 1
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, inner_sub_left,
      real_inner_smul_left]
    ring
  simp_rw [e1]
  rw [ENNReal.tsum_mul_left]
  have hb := annulusDtNOp_diag_sum_le τ hs hst.le hL
  have e2 : ∀ n : ℤ, ENNReal.ofReal ((t - t / 2) /
      (Real.sqrt (min 1 (4 * t)) * traceWeight ((n : ℝ) + τ) ^ 2)) =
      ENNReal.ofReal (t / 2) * ENNReal.ofReal
        (1 / (Real.sqrt (min 1 (4 * t)) * traceWeight ((n : ℝ) + τ) ^ 2)) := fun n => by
    rw [← ENNReal.ofReal_mul hs.le]; congr 1; ring
  simp_rw [e2] at hb
  rw [ENNReal.tsum_mul_left] at hb
  calc ENNReal.ofReal (t - t / 2)⁻¹ * (ENNReal.ofReal (2 * π) * ∑' k, ENNReal.ofReal
        ⟪(annulusDtNOp τ t L - annulusDtNOp τ (t / 2) L) (twoCircleBasis k), twoCircleBasis k⟫_ℝ)
      ≤ ENNReal.ofReal (t - t / 2)⁻¹ * (ENNReal.ofReal (2 * π) * (4 * (ENNReal.ofReal (t / 2) *
          ∑' n : ℤ, ENNReal.ofReal
            (1 / (Real.sqrt (min 1 (4 * t)) * traceWeight ((n : ℝ) + τ) ^ 2))))) := by
        gcongr
    _ = _ := by
        rw [show t - t / 2 = t / 2 by ring]
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp]
        have h2 : (0 : ℝ) ≤ (t / 2)⁻¹ := by positivity
        have h3 : (0 : ℝ) ≤ (t / 2)⁻¹ * (2 * π) := by positivity
        have h4 : (0 : ℝ) ≤ (t / 2)⁻¹ * (2 * π) * 4 := by positivity
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h2,
          ← ENNReal.ofReal_mul h3, ← ENNReal.ofReal_mul h4]
        congr 2
        field_simp
        ring

/-- **The annulus part of the Poisson operator is Hilbert–Schmidt** (`0 ≤ τ ≤ 1`, `t > 0`). -/
theorem annulus_massSq_ne_top {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {L : ℝ} (hL : 0 < L) {t : ℝ}
    (ht : 0 < t) : massSq (annulusKerClosedForm τ hL) t twoCircleBasis ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
    (annulus_massSq_le τ hL ht)
  have := tsum_annulus_bound_ne_top hτ0 hτ1 (1 / Real.sqrt (min 1 (4 * t)))
  convert this using 3 with n
  rw [div_div]

/-! ### Reduction of `P(λ)` to the outside contribution -/

section Reduction

variable {V Vo H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Vo] [InnerProductSpace ℝ Vo] [CompleteSpace Vo]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **`P(t)` is HS iff the outside Poisson mass sum is finite**, for a splitting of the surface
form along the two-circle cut with annulus piece `annulusKerClosedForm τ hL`. -/
theorem isHilbertSchmidt_P_iff_outside {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {L : ℝ} (hL : 0 < L)
    {F : ClosedForm V TwoCircleTraceSpace H} {Fo : KerClosedForm Vo TwoCircleTraceSpace}
    (X : KerClosedSplitting (KerClosedForm.ofClosedForm F) Fo (annulusKerClosedForm τ hL))
    {t : ℝ} (ht : 0 < t) :
    IsHilbertSchmidt (F.P t) ↔ massSq Fo t twoCircleBasis ≠ ⊤ := by
  rw [isHilbertSchmidt_P_iff_massSq X ht twoCircleBasis]
  exact ⟨fun h => h.1, fun h => ⟨h, annulus_massSq_ne_top hτ0 hτ1 hL ht⟩⟩

/-- **`P(t)` is HS from the splitting `R = R_out + 2π N` and a finite outside diagonal sum**
(no splitting object needed; `R_out` arbitrary). -/
theorem isHilbertSchmidt_P_of_R_eq_add_annulus {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {L : ℝ}
    (hL : 0 < L) {F : ClosedForm V TwoCircleTraceSpace H}
    (Ro : ℝ → TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hRt : F.R t = Ro t + (2 * π) • annulusDtNOp τ t L)
    (hRs : F.R s = Ro s + (2 * π) • annulusDtNOp τ s L)
    (hout : ∑' k, ENNReal.ofReal ⟪(Ro t - Ro s) (twoCircleBasis k), twoCircleBasis k⟫_ℝ ≠ ⊤) :
    IsHilbertSchmidt (F.P t) := by
  refine F.isHilbertSchmidt_P_of_diag hs hst twoCircleBasis ?_
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have hle : ∀ k, ENNReal.ofReal ⟪(F.R t - F.R s) (twoCircleBasis k), twoCircleBasis k⟫_ℝ ≤
      ENNReal.ofReal ⟪(Ro t - Ro s) (twoCircleBasis k), twoCircleBasis k⟫_ℝ +
        ENNReal.ofReal (2 * π) * ENNReal.ofReal ⟪(annulusDtNOp τ t L - annulusDtNOp τ s L)
          (twoCircleBasis k), twoCircleBasis k⟫_ℝ := fun k => by
    rw [← ENNReal.ofReal_mul hpi]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_add_le)
    congr 1
    rw [hRt, hRs]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, inner_sub_left, inner_add_left, real_inner_smul_left]
    ring
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
  exact ENNReal.add_ne_top.2 ⟨hout, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (annulusDtNOp_diag_sum_ne_top hτ0 hτ1 hs hst.le hL)⟩

end Reduction

end ArithCoh.Jorgenson.Gluing.HilbertSchmidt
