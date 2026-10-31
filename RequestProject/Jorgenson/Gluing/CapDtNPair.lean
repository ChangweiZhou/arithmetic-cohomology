module

public import RequestProject.Jorgenson.Gluing.CapDtNOperator
public import RequestProject.Jorgenson.Gluing.ConvergenceSplit
public import RequestProject.Jorgenson.Gluing.ConvergenceGate

/-!
# The cap inner DtN, part 3: the `a`-component of `PairComparison`

**The cap disk of the matched capped base.** Cap radius `δ = capRadius L`, cut `|z| = r₀`
(`√2 δ < r₀ < ¼`), `S = log r₀`, flat cylinder from `S₀ = log(√2 δ)` (`capTau δ S₀ = 2`), of
length **`capCutLength L r₀ = log(r₀/(√2 δ)) = L/2 + log(2√2 r₀)`** (`capCutLength_eq`).

* `CapModeSolutions δ μ S`: for every NS mode `n` a solution `u n` of the cap mode equation of
  `S + μ` on `(-∞, S]` with the tip condition `v v' → 0` (`capTip_of_regular` gives it for
  sections smooth at the tip), nonvanishing at `S₀` and `S`. Its Robin data
  `robin n = u'(S₀)/u(S₀) ≥ 0` (`robin_nonneg`, Lichnerowicz) and cut-circle DtN
  `cutDtN n = u'(S)/u(S)` (by `capMode_energy_tendsto` the mode energy of the cap disk is
  `¼(cutDtN n − ν) u(S)²`).
* `capDiskOp C₁ C₂ = (2π) • modeBlockOp (diagBlock (capDiskEntry C₁.cutDtN) (capDiskEntry C₂.cutDtN))`:
  the DtN of the two cap disks in the capped trace coordinates (`capγ` ordering: first chart,
  second chart).
* **`capDiskOp_eq_capInnerDtN`** (mode block formula): `capDiskOp C₁ C₂ =
  capInnerDtN (capCutLength L r₀) μ C₁.robin C₂.robin`.

**The `a`-input.** For the NS fibre form `fibreForm … τ … ρ₁ ρ₂` and the capped form
`cappedForm … L … r₀`, `ℓ = log(ρ₂/ρ₁)`, `T = capCutLength L r₀`, `μ > 0`, the identification
`U = capFibreIso p q` and the `X°` hypothesis `hX : U (R_cap(μ) − capDiskOp C₁ C₂) U⁻¹ = R_out(μ)`
(the outside pieces coincide):

* **`fibre_cap_norm_R_sub_conjL_le`**: `ℓ ≥ 2`, `T ≥ 1`:
  `‖R_fib(μ) − U R_cap(μ) U⁻¹‖ ≤ 2π·16 e^{−ℓ/2} + 2π·16 e^{−T}`;
* **`fibre_cap_norm_R_sub_conjL_le_decay`**: `ℓ ≥ 4`, `T ≥ 2`:
  `‖R_fib(μ) − U R_cap(μ) U⁻¹‖ ≤ capPairA ℓ T μ`,
  `capPairA ℓ T μ = 2π·16 (1 + √(4μ)) (e^{−ℓ/4} e^{−√(4μ) ℓ/2} + e^{−T/2} e^{−√(4μ) T})`;
* `capPairA_anti` (antitone in `ℓ`, `T`: uniform bounds for `hdom` once `ℓ_m ≥ ℓ*`, `T_m ≥ T*`),
  `tendsto_capPairA` (`→ 0` for `ℓ_m, T_m → ∞`, e.g. `Lcap m → ∞`: `tendsto_capCutLength`);
* **`matchedPair_a_input`**: the statement in the indexing of `matchedPair_hdd_of_comparison`:
  for all `m`, `λ > 0` there is the unitary `U` of `PairComparison` with
  `‖R_fib − U R_cap U⁻¹‖ ≤ a m λ := capPairA (ℓ m) (T m) λ`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Manifold
open Set Filter Topology
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.CappedHS

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CapDtN

/-! ### The cap disk of the matched capped base -/

/-- The flat-cylinder length of the cap disk `|z| < r₀`: `log(r₀/(√2 δ))`, `δ = capRadius L`. -/
def capCutLength (L r₀ : ℝ) : ℝ := Real.log (r₀ / (Real.sqrt 2 * capRadius L))

theorem sqrt_two_mul_capRadius_pos (L : ℝ) : 0 < Real.sqrt 2 * capRadius L :=
  mul_pos (Real.sqrt_pos.2 (by norm_num)) (capRadius_pos L)

theorem capCutLength_eq (L : ℝ) {r₀ : ℝ} (hr : 0 < r₀) :
    capCutLength L r₀ = L / 2 + Real.log (2 * Real.sqrt 2 * r₀) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := by positivity
  have hE : Real.exp (L / 2) * Real.exp (-(L / 2)) = 1 := by rw [← Real.exp_add]; simp
  have e : r₀ / (Real.sqrt 2 * capRadius L) = 2 * Real.sqrt 2 * r₀ * Real.exp (L / 2) := by
    rw [div_eq_iff (sqrt_two_mul_capRadius_pos L).ne', capRadius, show -L / 2 = -(L / 2) by ring]
    linear_combination (-(r₀ * (Real.exp (L / 2) * Real.exp (-(L / 2))) / 2)) * h2 - r₀ * hE
  rw [capCutLength, e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem capCutLength_eq_sub (L : ℝ) {r₀ : ℝ} (hr : 0 < r₀) :
    capCutLength L r₀ = Real.log r₀ - Real.log (Real.sqrt 2 * capRadius L) := by
  rw [capCutLength, Real.log_div hr.ne' (sqrt_two_mul_capRadius_pos L).ne']

theorem tendsto_capCutLength {Lcap : ℕ → ℝ} (h : Tendsto Lcap atTop atTop) {r₀ : ℝ}
    (hr : 0 < r₀) : Tendsto (fun m => capCutLength (Lcap m) r₀) atTop atTop := by
  simp_rw [capCutLength_eq _ hr]
  exact (tendsto_atTop_add_const_right _ _ (h.atTop_div_const (by norm_num : (0 : ℝ) < 2)))

/-- **Cap mode solutions** of `S + μ` on the cap disk `s ≤ S` of `capProfile' δ`, one per NS mode,
with the tip condition, nonvanishing at the start `S₀ = log(√2 δ)` of the flat cylinder and at
the cut `S`. -/
structure CapModeSolutions (δ μ S : ℝ) where
  u : ℤ → ℝ → ℝ
  u' : ℤ → ℝ → ℝ
  hu : ∀ n, ∀ s ∈ Iic S, HasDerivAt (u n) (u' n s) s
  hu' : ∀ n : ℤ, ∀ s ∈ Iic S, HasDerivAt (u' n)
    (capPhiD δ s * u' n s + (((n : ℝ) + 1 / 2) ^ 2 - ((n : ℝ) + 1 / 2) * capPhiD δ s +
      4 * μ * Real.exp (2 * capPhi δ s)) * u n s) s
  htip : ∀ n, Tendsto (fun s => capConj (capPhi δ) (u n) s *
    capConjD (capPhi δ) (capPhiD δ) (u n) (u' n) s) atBot (𝓝 0)
  hS₀ : ∀ n, u n (Real.log (Real.sqrt 2 * δ)) ≠ 0
  hS : ∀ n, u n S ≠ 0

namespace CapModeSolutions

variable {δ μ S : ℝ} (C : CapModeSolutions δ μ S)

/-- The Robin coefficient of the convex cap at the start of the flat cylinder. -/
def robin (n : ℤ) : ℝ := C.u' n (Real.log (Real.sqrt 2 * δ)) / C.u n (Real.log (Real.sqrt 2 * δ))

/-- The cut-circle DtN `u'(S)/u(S)` (outward normal `+∂_s`). -/
def cutDtN (n : ℤ) : ℝ := C.u' n S / C.u n S

theorem robin_nonneg (hδ : 0 < δ) (hμ : 0 ≤ μ) (hS : Real.log (Real.sqrt 2 * δ) ≤ S) (n : ℤ) :
    0 ≤ C.robin n := by
  have sub : Iic (Real.log (Real.sqrt 2 * δ)) ⊆ Iic S := Iic_subset_Iic.mpr hS
  exact (capCut_robin_nonneg hδ hμ (fun s hs => C.hu n s (sub hs)) (fun s hs => C.hu' n s (sub hs))
    (C.htip n) (capTau_log_sqrt_two_mul hδ).ge (C.hS₀ n)).1

/-- **The mode block formula** for the cap disk: `cutDtN n = capDtN κ_ν (S − S₀) (robin n)`. -/
theorem cutDtN_eq (hδ : 0 < δ) (hμ : 0 < μ) (hS : Real.log (Real.sqrt 2 * δ) ≤ S) (n : ℤ) :
    C.cutDtN n = capCutDtN (S - Real.log (Real.sqrt 2 * δ)) μ C.robin n := by
  have sub : Icc (Real.log (Real.sqrt 2 * δ)) S ⊆ Iic S := Icc_subset_Iic_self
  have h := capCut_dtN_eq_capDtN hδ (ν := (n : ℝ) + 1 / 2) hμ hS
    (capTau_log_sqrt_two_mul hδ).ge (C.robin_nonneg hδ hμ.le hS n)
    (fun s hs => C.hu n s (sub hs)) (fun s hs => C.hu' n s (sub hs))
    (by rw [robin]; field_simp [C.hS₀ n])
  rw [cutDtN, capCutDtN, ← h]
  field_simp [C.hS n]

end CapModeSolutions

/-- **The DtN of the two cap disks** in the capped trace coordinates, from the cut-circle DtNs
of the cap mode solutions. -/
def capDiskOp {δ μ S : ℝ} (C₁ C₂ : CapModeSolutions δ μ S) :
    TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace :=
  (2 * π) • modeBlockOp (diagBlock (capDiskEntry C₁.cutDtN) (capDiskEntry C₂.cutDtN))

/-- **The cap disk DtN is `capInnerDtN`** (flat-cylinder length `capCutLength L r₀`, Robin data
of the convex caps). -/
theorem capDiskOp_eq_capInnerDtN {L r₀ μ : ℝ} (hμ : 0 < μ)
    (h₁ : Real.sqrt 2 * capRadius L < r₀)
    (C₁ C₂ : CapModeSolutions (capRadius L) μ (Real.log r₀)) :
    capDiskOp C₁ C₂ = capInnerDtN (capCutLength L r₀) μ C₁.robin C₂.robin := by
  have hδ := capRadius_pos L
  have hr : 0 < r₀ := (sqrt_two_mul_capRadius_pos L).trans h₁
  have hS : Real.log (Real.sqrt 2 * capRadius L) ≤ Real.log r₀ :=
    Real.log_le_log (sqrt_two_mul_capRadius_pos L) h₁.le
  have e₁ : C₁.cutDtN = capCutDtN (capCutLength L r₀) μ C₁.robin := funext fun n => by
    rw [C₁.cutDtN_eq hδ hμ hS n, capCutLength_eq_sub L hr]
  have e₂ : C₂.cutDtN = capCutDtN (capCutLength L r₀) μ C₂.robin := funext fun n => by
    rw [C₂.cutDtN_eq hδ hμ hS n, capCutLength_eq_sub L hr]
  rw [capDiskOp, capInnerDtN, e₁, e₂]

/-! ### The `a`-bound -/

/-- The explicit `a` of the pair: `2π·16 (1 + √(4μ)) (e^{−ℓ/4} e^{−√(4μ)ℓ/2} + e^{−T/2} e^{−√(4μ)T})`. -/
def capPairA (ℓ T μ : ℝ) : ℝ :=
  2 * π * (16 * ((1 + Real.sqrt (4 * μ)) *
    (Real.exp (-(ℓ / 4)) * Real.exp (-(Real.sqrt (4 * μ) * ℓ / 2)) +
      Real.exp (-(T / 2)) * Real.exp (-(Real.sqrt (4 * μ) * T)))))

theorem capPairA_nonneg (ℓ T μ : ℝ) : 0 ≤ capPairA ℓ T μ := by
  unfold capPairA; have := Real.sqrt_nonneg (4 * μ); positivity

/-- `capPairA` is antitone in `ℓ` and `T`. -/
theorem capPairA_anti {ℓ ℓ' T T' : ℝ} (hℓ : ℓ ≤ ℓ') (hT : T ≤ T') (μ : ℝ) :
    capPairA ℓ' T' μ ≤ capPairA ℓ T μ := by
  have hs := Real.sqrt_nonneg (4 * μ)
  unfold capPairA
  have h1 : Real.exp (-(ℓ' / 4)) ≤ Real.exp (-(ℓ / 4)) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(Real.sqrt (4 * μ) * ℓ' / 2)) ≤ Real.exp (-(Real.sqrt (4 * μ) * ℓ / 2)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : Real.exp (-(T' / 2)) ≤ Real.exp (-(T / 2)) := Real.exp_le_exp.mpr (by linarith)
  have h4 : Real.exp (-(Real.sqrt (4 * μ) * T')) ≤ Real.exp (-(Real.sqrt (4 * μ) * T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h12 := mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
  have h34 := mul_le_mul h3 h4 (Real.exp_pos _).le (Real.exp_pos _).le
  have : (1 + Real.sqrt (4 * μ)) * (Real.exp (-(ℓ' / 4)) *
      Real.exp (-(Real.sqrt (4 * μ) * ℓ' / 2)) + Real.exp (-(T' / 2)) *
      Real.exp (-(Real.sqrt (4 * μ) * T'))) ≤ (1 + Real.sqrt (4 * μ)) *
      (Real.exp (-(ℓ / 4)) * Real.exp (-(Real.sqrt (4 * μ) * ℓ / 2)) +
      Real.exp (-(T / 2)) * Real.exp (-(Real.sqrt (4 * μ) * T))) :=
    mul_le_mul_of_nonneg_left (add_le_add h12 h34) (by positivity)
  have hπ := Real.two_pi_pos
  nlinarith

/-- `capPairA (ℓ m) (T m) μ → 0` when `ℓ m → ∞` and `T m → ∞`. -/
theorem tendsto_capPairA {ℓ T : ℕ → ℝ} (hℓ : Tendsto ℓ atTop atTop) (hT : Tendsto T atTop atTop)
    (μ : ℝ) : Tendsto (fun m => capPairA (ℓ m) (T m) μ) atTop (𝓝 0) := by
  have hs := Real.sqrt_nonneg (4 * μ)
  have e1 : Tendsto (fun m => Real.exp (-(ℓ m / 4))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hℓ.atTop_div_const (by norm_num))
  have e3 : Tendsto (fun m => Real.exp (-(T m / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hT.atTop_div_const (by norm_num))
  have b2 : ∀ᶠ m in atTop, ‖Real.exp (-(Real.sqrt (4 * μ) * ℓ m / 2))‖ ≤ 1 := by
    filter_upwards [hℓ.eventually_ge_atTop 0] with m hm
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have := mul_nonneg hs hm; linarith
  have b4 : ∀ᶠ m in atTop, ‖Real.exp (-(Real.sqrt (4 * μ) * T m))‖ ≤ 1 := by
    filter_upwards [hT.eventually_ge_atTop 0] with m hm
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have := mul_nonneg hs hm; linarith
  have t12 := e1.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le b2)
  have t34 := e3.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le b4)
  have h := ((t12.add t34).const_mul (1 + Real.sqrt (4 * μ))).const_mul 16 |>.const_mul (2 * π)
  simp only [add_zero, mul_zero] at h
  exact h

section Pair

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Degeneration.Conformal

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (τ : Parameter) {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  (L : ℝ) {r₀ : ℝ} (hr₁ : Real.sqrt 2 * capRadius L < r₀) (hr₂ : r₀ < 1 / 4)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The `a` of `PairComparison`** (fibre form against capped form): for `μ > 0`, `ℓ ≥ 2`,
`T = capCutLength L r₀ ≥ 1`, under the `X°` hypothesis `hX` for `U = capFibreIso p q`,
`‖R_fib(μ) − U R_cap(μ) U⁻¹‖ ≤ 2π·16 e^{−ℓ/2} + 2π·16 e^{−T}`. -/
theorem fibre_cap_norm_R_sub_conjL_le {μ : ℝ} (hμ : 0 < μ) (hℓ : 2 ≤ Real.log (ρ₂ / ρ₁))
    (hT : 1 ≤ capCutLength L r₀) (C₁ C₂ : CapModeSolutions (capRadius L) μ (Real.log r₀))
    {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (hX : conjL (capFibreIso hp hq)
      ((cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L hr₁ hr₂).R μ - capDiskOp C₁ C₂) =
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) h₁ h₁₂ h₂).R μ) :
    ‖(fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).R μ -
        conjL (capFibreIso hp hq) ((cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L hr₁ hr₂).R μ)‖ ≤
      2 * π * (16 * Real.exp (-(Real.log (ρ₂ / ρ₁) / 2))) +
        2 * π * (16 * Real.exp (-capCutLength L r₀)) := by
  have hδ := capRadius_pos L
  have hb : ∀ (C : CapModeSolutions (capRadius L) μ (Real.log r₀)) n, 0 ≤ C.robin n := fun C n =>
    C.robin_nonneg hδ hμ.le (Real.log_le_log (sqrt_two_mul_capRadius_pos L) hr₁.le) n
  rw [capDiskOp_eq_capInnerDtN hμ hr₁] at hX
  have h := nsFibre_norm_R_sub_conjL_le B τ S P e₁ e₂ he₁ he₂ hcharts A
    (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) h₁ h₁₂ h₂ hμ hℓ
    (capFibreIso hp hq) hX
  obtain ⟨hN, hTr⟩ := traceNorm_halfCyl_sub_conj_capInnerDtN_le hp hq hμ hT (hb C₁) (hb C₂)
  exact h.trans (add_le_add le_rfl (hN.opNorm_le_traceNorm.trans hTr))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The `a` of `PairComparison`, decaying in `μ`**: for `ℓ ≥ 4`, `T ≥ 2`,
`‖R_fib(μ) − U R_cap(μ) U⁻¹‖ ≤ capPairA ℓ T μ`. -/
theorem fibre_cap_norm_R_sub_conjL_le_decay {μ : ℝ} (hμ : 0 < μ) (hℓ : 4 ≤ Real.log (ρ₂ / ρ₁))
    (hT : 2 ≤ capCutLength L r₀) (C₁ C₂ : CapModeSolutions (capRadius L) μ (Real.log r₀))
    {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (hX : conjL (capFibreIso hp hq)
      ((cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L hr₁ hr₂).R μ - capDiskOp C₁ C₂) =
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) h₁ h₁₂ h₂).R μ) :
    ‖(fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).R μ -
        conjL (capFibreIso hp hq) ((cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L hr₁ hr₂).R μ)‖ ≤
      capPairA (Real.log (ρ₂ / ρ₁)) (capCutLength L r₀) μ := by
  have hδ := capRadius_pos L
  have hb : ∀ (C : CapModeSolutions (capRadius L) μ (Real.log r₀)) n, 0 ≤ C.robin n := fun C n =>
    C.robin_nonneg hδ hμ.le (Real.log_le_log (sqrt_two_mul_capRadius_pos L) hr₁.le) n
  rw [capDiskOp_eq_capInnerDtN hμ hr₁] at hX
  have hℓ2 : 2 ≤ Real.log (ρ₂ / ρ₁) := by linarith
  have hT1 : 1 ≤ capCutLength L r₀ := by linarith
  obtain ⟨hNa, -⟩ := traceNorm_annulusDtNOp_sub_halfCyl_le hμ hℓ2
  have h := norm_R_sub_conjL_le (capFibreIso hp hq)
    (nsTwoCircle_R_eq_add_annulus'' B τ S P e₁ e₂ he₁ he₂ hcharts A
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) h₁ h₁₂ h₂ hμ) hX hNa
  have hA := traceNorm_annulusDtNOp_sub_halfCyl_le_decay hμ hℓ
  obtain ⟨hN, -⟩ := traceNorm_halfCyl_sub_conj_capInnerDtN_le hp hq hμ hT1 (hb C₁) (hb C₂)
  have hC := traceNorm_halfCyl_sub_conj_capInnerDtN_le_decay hp hq hμ hT (hb C₁) (hb C₂)
  refine h.trans ?_
  have hπ := Real.two_pi_pos
  have h1 := mul_le_mul_of_nonneg_left hA hπ.le
  have h2 := hN.opNorm_le_traceNorm.trans hC
  unfold capPairA
  nlinarith

end Pair

/-! ### The `a`-input of `matchedPair_hdd_of_comparison` -/

section Gate

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Degeneration.Conformal

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (τ : ℕ → Parameter) (Lcap : ℕ → ℝ)
  {ρ₁ ρ₂ : ℕ → ℝ} (hρ₁ : ∀ m, 4 * ‖(τ m).value‖ < ρ₁ m) (hρ₁₂ : ∀ m, ρ₁ m < ρ₂ m)
  (hρ₂ : ∀ m, ρ₂ m < 1 / 4)
  {r₀ : ℝ} (hr₁ : ∀ m, Real.sqrt 2 * capRadius (Lcap m) < r₀) (hr₂ : r₀ < 1 / 4)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The `a`-component input of `matchedPair_hdd_of_comparison`** for one member of the pair:
with `ℓ_m = log(ρ₂ m/ρ₁ m) ≥ 4`, `T_m = capCutLength (Lcap m) r₀ ≥ 2`, cap mode solutions
`C₁ m λ`, `C₂ m λ` of the two cap disks, phases `p m λ`, `q m λ` and the `X°` hypothesis, for all
`m` and `λ > 0` the unitary `U = capFibreIso` satisfies
`‖R_fib(λ) − U R_cap(λ) U⁻¹‖ ≤ a m λ`, `a m λ = capPairA ℓ_m T_m λ`; moreover `a m λ → 0`
pointwise when `ℓ_m, T_m → ∞`, and `a` is antitone in `ℓ_m, T_m` (`capPairA_anti`). -/
theorem matchedPair_a_input
    (hℓ : ∀ m, 4 ≤ Real.log (ρ₂ m / ρ₁ m)) (hT : ∀ m, 2 ≤ capCutLength (Lcap m) r₀)
    (C₁ C₂ : ∀ (m : ℕ) (lam : ℝ), CapModeSolutions (capRadius (Lcap m)) lam (Real.log r₀))
    (p q : ℕ → ℝ → ℤ → ℂ) (hp : ∀ m lam n, ‖p m lam n‖ = 1) (hq : ∀ m lam n, ‖q m lam n‖ = 1)
    (hX : ∀ m lam, 0 < lam → conjL (capFibreIso (hp m lam) (hq m lam))
      ((cappedForm B S hcharts A P e₁ e₂ he₁ he₂ (Lcap m) (hr₁ m) hr₂).R lam -
        capDiskOp (C₁ m lam) (C₂ m lam)) =
      (nsOutside B (τ m) S P e₁ e₂ he₁ he₂ hcharts A
        (plumbingSpinAnalyticPartition B (τ m) S P e₁ e₂ he₁ he₂ hcharts)
        (hρ₁ m) (hρ₁₂ m) (hρ₂ m)).R lam) :
    (∀ m lam, 0 < lam → ∃ U : CollarDtN.TwoCircleTraceSpace ≃ₗᵢ[ℝ]
        CollarDtN.TwoCircleTraceSpace,
      ‖(fibreForm B S hcharts A P e₁ e₂ he₁ he₂ (τ m) (hρ₁ m) (hρ₁₂ m) (hρ₂ m)).R lam -
        conjL U ((cappedForm B S hcharts A P e₁ e₂ he₁ he₂ (Lcap m) (hr₁ m) hr₂).R lam)‖ ≤
      capPairA (Real.log (ρ₂ m / ρ₁ m)) (capCutLength (Lcap m) r₀) lam) ∧
    (Tendsto (fun m => Real.log (ρ₂ m / ρ₁ m)) atTop atTop → Tendsto Lcap atTop atTop →
      ∀ lam, Tendsto (fun m => capPairA (Real.log (ρ₂ m / ρ₁ m))
        (capCutLength (Lcap m) r₀) lam) atTop (𝓝 0)) := by
  refine ⟨fun m lam hlam => ⟨capFibreIso (hp m lam) (hq m lam), ?_⟩, fun hℓ' hL lam => ?_⟩
  · exact fibre_cap_norm_R_sub_conjL_le_decay B S hcharts A P e₁ e₂ he₁ he₂ (τ m) (hρ₁ m)
      (hρ₁₂ m) (hρ₂ m) (Lcap m) (hr₁ m) hr₂ hlam (hℓ m) (hT m) (C₁ m lam) (C₂ m lam)
      (hp m lam) (hq m lam) (hX m lam hlam)
  · have hr : 0 < r₀ := (sqrt_two_mul_capRadius_pos (Lcap 0)).trans (hr₁ 0)
    exact tendsto_capPairA hℓ' (tendsto_capCutLength hL hr) lam

end Gate

end ArithCoh.Jorgenson.Gluing.CapDtN
