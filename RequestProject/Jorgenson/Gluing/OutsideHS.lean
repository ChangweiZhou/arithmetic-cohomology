module

public import RequestProject.Jorgenson.Gluing.OutsideHSUpper

/-!
# The outside diagonal sum on the NS fibre is finite: `P(t)` is Hilbert–Schmidt (B6 / T1)

**Main result** `nsOutside_diag_sum_ne_top`: for `0 < s < t`,
`Σ_k ⟪(R_out(t) − R_out(s)) b_k, b_k⟫ < ∞` (`b = twoCircleBasis`), for the outside piece
`nsOutside` of the flat-neck NS two-circle cut. Hence, unconditionally,

* `nsTwoCircle_isHilbertSchmidt_P`: the fibre Poisson operator `P(t)` is Hilbert–Schmidt;
* `nsTwoCircle_trace_identity`: `G_t − G_{D,t}` and `R′(t)` are nuclear and
  `Tr(G_t − G_{D,t}) = Tr(R(t)⁻¹ R′(t))`.

Proof. Fix flat collars `[r₁, ρ₁]`, `[ρ₂, r₂]` inside the outside region. For a basis vector at
circle 1 (mode `n`, `ν = n + ½`, `κ_μ = √(ν² + 4μ)`, `w = max 1 |ν|`):

* upper bound (Dirichlet test section, `nsOutside_R_upper_fst`):
  `⟪R_out(t) b, b⟫ ≤ π/2 · ((κ_t − ν) + ℓ₁ M² e^{−κ_t R/2}) / w`;
* lower bound (free-end collar, `nsOutside_qt_lower_fst`):
  `⟪R_out(s) b, b⟫ ≥ π/2 · lowR(κ_s) / w ≥ π/2 · (κ_s − ν − 3/(s ℓ₁⁴ κ_s)) / w`;

so the diagonal entry is `≤ π/2 · K/(√(min 1 4s) w²)` (`gap_le`), summable over `ℤ`;
symmetrically at circle 2.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology ENNReal
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.HilbertSchmidt

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### The scalar gap estimate -/

theorem exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos x) hx, one_mul, one_mul]
  linarith [Real.add_one_lt_exp hx.ne']

/-- **The per-mode gap**: if `low ≥ κ_s − 3/(s ℓ⁴ κ_s)`, then
`(κ_t + ℓ M² e^{−κ_t R/2}) − low ≤ (4(t−s) + 2ℓM²/R + 3/(sℓ⁴)) / (√(min 1 (4s)) w_ν)`. -/
theorem gap_le (ν : ℝ) {s t ℓ M R : ℝ} (hs : 0 < s) (hst : s ≤ t) (hℓ : 0 < ℓ) (hR : 0 < R)
    {low : ℝ} (hlow : collarKappa ν s - 3 / (s * ℓ ^ 4 * collarKappa ν s) ≤ low) :
    (collarKappa ν t + ℓ * M ^ 2 * Real.exp (-(collarKappa ν t * R / 2))) - low ≤
      (4 * (t - s) + 2 * ℓ * M ^ 2 / R + 3 / (s * ℓ ^ 4)) /
        (Real.sqrt (min 1 (4 * s)) * traceWeight ν) := by
  have ht := hs.trans_le hst
  have hκs := collarKappa_pos ν hs
  have hκt := collarKappa_pos ν ht
  have hmono := collarKappa_mono ν hst
  have hsub := collarKappa_sub_le ν hs hst
  have hge := collarKappa_ge ν hs
  have hc0 : 0 < Real.sqrt (min 1 (4 * s)) * traceWeight ν :=
    mul_pos (Real.sqrt_pos.2 (lt_min one_pos (by linarith))) (traceWeight_pos ν)
  have he := exp_neg_le_inv (x := collarKappa ν t * R / 2) (by positivity)
  set κs := collarKappa ν s
  set κt := collarKappa ν t
  set c := Real.sqrt (min 1 (4 * s)) * traceWeight ν
  have hts : 0 ≤ t - s := by linarith
  have hM2 : 0 ≤ ℓ * M ^ 2 := by positivity
  -- each term is `≤ (·)/κs`
  have t1 : 4 * (t - s) / κt ≤ 4 * (t - s) / κs :=
    div_le_div_of_nonneg_left (by positivity) hκs hmono
  have t2 : ℓ * M ^ 2 * Real.exp (-(κt * R / 2)) ≤ 2 * ℓ * M ^ 2 / R / κs := by
    calc ℓ * M ^ 2 * Real.exp (-(κt * R / 2)) ≤ ℓ * M ^ 2 * (1 / (κt * R / 2)) :=
          mul_le_mul_of_nonneg_left he hM2
      _ = 2 * ℓ * M ^ 2 / R / κt := by field_simp
      _ ≤ 2 * ℓ * M ^ 2 / R / κs := div_le_div_of_nonneg_left (by positivity) hκs hmono
  have t3 : 3 / (s * ℓ ^ 4 * κs) = 3 / (s * ℓ ^ 4) / κs := by rw [div_div]
  have hK : 0 ≤ 4 * (t - s) + 2 * ℓ * M ^ 2 / R + 3 / (s * ℓ ^ 4) := by positivity
  have hfin : (4 * (t - s) + 2 * ℓ * M ^ 2 / R + 3 / (s * ℓ ^ 4)) / κs ≤
      (4 * (t - s) + 2 * ℓ * M ^ 2 / R + 3 / (s * ℓ ^ 4)) / c :=
    div_le_div_of_nonneg_left hK hc0 hge
  have hsplit : (4 * (t - s) + 2 * ℓ * M ^ 2 / R + 3 / (s * ℓ ^ 4)) / κs =
      4 * (t - s) / κs + 2 * ℓ * M ^ 2 / R / κs + 3 / (s * ℓ ^ 4) / κs := by ring
  linarith

/-- Assembly of one diagonal entry from the upper and lower bounds and the gap. -/
theorem entry_le_of_bounds {X Y U Lw K Kt c w : ℝ} (hw : 0 < w) (hc : 0 < c) (hK : 0 ≤ K)
    (hKt : K ≤ Kt) (hU : X ≤ π / 2 * U / w) (hL : π / 2 * Lw / w ≤ Y)
    (hg : U - Lw ≤ K / (c * w)) :
    X - Y ≤ π / 2 * Kt / c / w ^ 2 := by
  have hπ : 0 < π / 2 := by positivity
  have h1 : X - Y ≤ π / 2 * (U - Lw) / w := by
    have : π / 2 * U / w - π / 2 * Lw / w = π / 2 * (U - Lw) / w := by ring
    linarith
  have h2 : π / 2 * (U - Lw) / w ≤ π / 2 * (K / (c * w)) / w :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg hπ.le) hw.le
  have h3 : π / 2 * (K / (c * w)) / w ≤ π / 2 * (Kt / (c * w)) / w :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hKt (by positivity)) hπ.le) hw.le
  have h4 : π / 2 * (Kt / (c * w)) / w = π / 2 * Kt / c / w ^ 2 := by
    field_simp
  linarith

theorem inner_twoVec_self (k : TwoIdx) : ⟪twoVec k, twoVec k⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, orthonormal_twoVec.1 k, one_pow]

/-! ### The NS fibre -/

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open scoped Manifold

section NSFinal

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

variable {r₁ r₂ : ℝ} (k₁ : 4 * ‖τ.value‖ < r₁) (k₁₁ : r₁ < ρ₁) (k₂₂ : ρ₂ < r₂) (k₂ : r₂ < 1 / 4)

include k₁ k₁₁ k₂₂ k₂ in
set_option maxHeartbeats 4000000 in
/-- **Lower bound at circle 1**: `π/2 · lowR(κ_μ) / w ≤ ⟪R_out(μ) b_{(0,n,r)}, b⟫`. -/
theorem nsOutside_R_lower_fst {μ : ℝ} (hμ : 0 < μ) (n : ℤ) (r : Bool) :
    π / 2 * lowR (collarKappa ((n : ℝ) + 1 / 2) μ) ((n : ℝ) + 1 / 2) (Real.log (ρ₁ / r₁)) /
        traceWeight ((n : ℝ) + 1 / 2) ≤
      ⟪(nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ (twoVec (0, n, r)),
        twoVec (0, n, r)⟫_ℝ := by
  rw [KerClosedForm.inner_R _ hμ]
  have h := nsOutside_qt_lower_fst B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₁ k₁₁ k₂₂ k₂ hμ
    n r ((nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).E μ (twoVec (0, n, r)))
  rw [KerClosedForm.γ_E _ hμ, inner_twoVec_self] at h
  refine le_trans (le_of_eq ?_) h
  ring

include k₁ k₁₁ k₂₂ k₂ in
set_option maxHeartbeats 4000000 in
/-- **Lower bound at circle 2**: `π/2 · lowL(κ_μ) / w ≤ ⟪R_out(μ) b_{(1,n,r)}, b⟫`. -/
theorem nsOutside_R_lower_snd {μ : ℝ} (hμ : 0 < μ) (n : ℤ) (r : Bool) :
    π / 2 * lowL (collarKappa ((n : ℝ) + 1 / 2) μ) ((n : ℝ) + 1 / 2) (Real.log (r₂ / ρ₂)) /
        traceWeight ((n : ℝ) + 1 / 2) ≤
      ⟪(nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ (twoVec (1, n, r)),
        twoVec (1, n, r)⟫_ℝ := by
  rw [KerClosedForm.inner_R _ hμ]
  have h := nsOutside_qt_lower_snd B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₁ k₁₁ k₂₂ k₂ hμ
    n r ((nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).E μ (twoVec (1, n, r)))
  rw [KerClosedForm.γ_E _ hμ, inner_twoVec_self] at h
  refine le_trans (le_of_eq ?_) h
  ring

include k₁ k₁₁ k₂₂ k₂ in
set_option maxHeartbeats 1000000 in
/-- **Diagonal entries of `R_out(t) − R_out(s)` are `O(w⁻²)`**, uniformly. -/
theorem nsOutside_diag_entry_le {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ C : ℝ, ∀ k : TwoIdx,
      ⟪((nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R t -
          (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R s) (twoVec k), twoVec k⟫_ℝ ≤
        C / traceWeight ((k.2.1 : ℝ) + 1 / 2) ^ 2 := by
  have ht := hs.trans hst
  have hℓ₁ : 0 < Real.log (ρ₁ / r₁) := annLength_pos τ k₁ k₁₁ (h₁₂.trans h₂)
  have hℓ₂ : 0 < Real.log (r₂ / ρ₂) := annLength_pos τ (h₁.trans h₁₂) k₂₂ k₂
  obtain ⟨M₁, R₁, hR₁, hU₁⟩ := nsOutside_R_upper_fst B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
    k₁ k₁₁
  obtain ⟨M₂, R₂, hR₂, hU₂⟩ := nsOutside_R_upper_snd B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
    k₂₂ k₂
  have hts : 0 ≤ t - s := by linarith
  obtain ⟨K₁, hK₁d⟩ : ∃ K, K = 4 * (t - s) + 2 * Real.log (ρ₁ / r₁) * M₁ ^ 2 / R₁ +
    3 / (s * Real.log (ρ₁ / r₁) ^ 4) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂d⟩ : ∃ K, K = 4 * (t - s) + 2 * Real.log (r₂ / ρ₂) * M₂ ^ 2 / R₂ +
    3 / (s * Real.log (r₂ / ρ₂) ^ 4) := ⟨_, rfl⟩
  have hK₁ : 0 ≤ K₁ := by rw [hK₁d]; positivity
  have hK₂ : 0 ≤ K₂ := by rw [hK₂d]; positivity
  have hc0 : 0 < Real.sqrt (min 1 (4 * s)) := Real.sqrt_pos.2 (lt_min one_pos (by linarith))
  refine ⟨π / 2 * (K₁ + K₂) / Real.sqrt (min 1 (4 * s)), ?_⟩
  rintro ⟨i, n, r⟩
  rw [ContinuousLinearMap.sub_apply, inner_sub_left]
  have hw := traceWeight_pos ((n : ℝ) + 1 / 2)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have hlow := lowR_ge (collarKappa_sq ((n : ℝ) + 1 / 2) hs.le) hs
      (abs_lt_collarKappa _ hs) hℓ₁
    have hg := gap_le ((n : ℝ) + 1 / 2) (M := M₁) hs hst.le hℓ₁ hR₁
      (low := lowR (collarKappa ((n : ℝ) + 1 / 2) s) ((n : ℝ) + 1 / 2) (Real.log (ρ₁ / r₁)) +
        ((n : ℝ) + 1 / 2)) (by linarith)
    rw [← hK₁d] at hg
    exact entry_le_of_bounds hw hc0 hK₁ (by linarith) (hU₁ t ht n r)
      (nsOutside_R_lower_fst B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₁ k₁₁ k₂₂ k₂ hs n r)
      (by linarith)
  · have hlow := lowL_ge (collarKappa_sq ((n : ℝ) + 1 / 2) hs.le) hs
      (abs_lt_collarKappa _ hs) hℓ₂
    have hg := gap_le ((n : ℝ) + 1 / 2) (M := M₂) hs hst.le hℓ₂ hR₂
      (low := lowL (collarKappa ((n : ℝ) + 1 / 2) s) ((n : ℝ) + 1 / 2) (Real.log (r₂ / ρ₂)) -
        ((n : ℝ) + 1 / 2)) (by linarith)
    rw [← hK₂d] at hg
    exact entry_le_of_bounds hw hc0 hK₂ (by linarith) (hU₂ t ht n r)
      (nsOutside_R_lower_snd B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₁ k₁₁ k₂₂ k₂ hs n r)
      (by linarith)

omit k₁ k₁₁ k₂₂ k₂ in
/-- **T1: the outside diagonal sum on the NS fibre is finite.** -/
theorem nsOutside_diag_sum_ne_top {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∑' k, ENNReal.ofReal
      ⟪((nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R t -
          (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R s) (twoCircleBasis k),
        twoCircleBasis k⟫_ℝ ≠ ⊤ := by
  obtain ⟨C, hC⟩ := nsOutside_diag_entry_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
    (r₁ := (4 * ‖τ.value‖ + ρ₁) / 2) (r₂ := (ρ₂ + 1 / 4) / 2) (by linarith) (by linarith)
    (by linarith) (by linarith) hs hst
  refine ne_top_of_le_ne_top
    (b := ∑' k : TwoIdx, ENNReal.ofReal (C / traceWeight ((k.2.1 : ℝ) + 1 / 2) ^ 2)) ?_
    (ENNReal.tsum_le_tsum fun k => by
      rw [twoCircleBasis_apply]; exact ENNReal.ofReal_le_ofReal (hC k))
  rw [tsum_twoIdx (fun n => ENNReal.ofReal (C / traceWeight ((n : ℝ) + 1 / 2) ^ 2))]
  exact ENNReal.mul_ne_top (by simp) (tsum_annulus_bound_ne_top (by norm_num) (by norm_num) C)

/-- **The NS fibre Poisson operator `P(t)` is Hilbert–Schmidt** (unconditionally). -/
theorem nsTwoCircle_isHilbertSchmidt_P {t : ℝ} (ht : 0 < t) :
    IsHilbertSchmidt
      ((plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)).P t) :=
  nsTwoCircle_isHilbertSchmidt_P_of_outside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
    (half_pos ht) (half_lt_self ht)
    (nsOutside_diag_sum_ne_top B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ (half_pos ht)
      (half_lt_self ht))

/-- **Krein trace identity on the NS fibre** (unconditionally): `G_t − G_{D,t}` and `R′(t)` are
nuclear and `Tr(G_t − G_{D,t}) = Tr(R(t)⁻¹ R′(t))`. -/
theorem nsTwoCircle_trace_identity {t : ℝ} (ht : 0 < t) :
    let F := plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
    IsNuclear ((F.toFormData t ht).resolvent - (F.toFormData t ht).dirichletResolvent) ∧
      IsNuclear (deriv F.R t) ∧
      trace ((F.toFormData t ht).resolvent - (F.toFormData t ht).dirichletResolvent) =
        trace ((F.toFormData t ht).dtnInv ∘L deriv F.R t) :=
  nsTwoCircle_trace_identity_of_outside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
    (half_pos ht) (half_lt_self ht)
    (nsOutside_diag_sum_ne_top B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ (half_pos ht)
      (half_lt_self ht))

end NSFinal

end ArithCoh.Jorgenson.Gluing.CollarDtN
