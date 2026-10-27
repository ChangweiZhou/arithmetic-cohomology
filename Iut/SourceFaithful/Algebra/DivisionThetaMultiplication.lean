import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Iut.SourceFaithful.Algebra.AristotleTask1
import Iut.SourceFaithful.Algebra.ThetaTripleProduct

/-!
# PART 2 — Odd division polynomial / exact Tate theta multiplication: checked kernel

Kernel namespace `GateAKernels.DivisionThetaMultiplication`.

Pinned objects (no other normalization is used):
* `θ_q(z) = ∑_{m∈ℤ} q^(m(m+1)/2) z^m` (`GateAKernels.Task1.theta`),
* `H_q(u) = u θ_q(-u²)` (`GateAKernels.Task1.thetaOdd`),
* `C_q = ∏_{k≥1}(1 - q^k)` (`GateAKernels.ThetaTriple.euler`),
* `D_q(t) = t θ_q(-t)` (`Dmul`), and the normalized product
  `Π_q(w) = ∏_{m≥1}(1 - q^m w)(1 - q^m w⁻¹)` (`sigmaProd`).

Machine-checked here:
* `theta_neg_eq`, `H_eq_sigma`, `D_eq_sigma`: `θ_q(-w) = C_q (1 - w⁻¹) Π_q(w)`,
  `H_q(u) = C_q (u - u⁻¹) Π_q(u²)`, `D_q(t) = C_q (t - 1) Π_q(t)`.
* `sigmaProd_one`: `Π_q(1) = C_q²`;  `continuousAt_sigmaProd_one`.
* `hasDerivAt_D_one`: **`D_q'(1) = C_q³`** (an honest `HasDerivAt` statement).
* `D_shift`, `H_div_p`, `H_div_p_pow`: automorphy `D_q(q t) = -t⁻¹ D_q(t)` and the reused
  half-period identity `H_q(u / p^j) = (-1)^j p^(-j²) u^(2j) H_q(u)` for `p² = q` (proved, not assumed).
* `psi_odd_eval_on_curve`, `leadingCoeff_preΨ_odd`, `natDegree_preΨ_odd`: compatibility with Mathlib's
  literal standard division polynomial `WeierstrassCurve.ψ` (`ψ₁ = 1`, `ψ₂ = 2Y + a₁X + a₃`, the usual
  recurrences): at any point of the curve, odd `ψ_n` equals the univariate `preΨ_n(x)`, whose
  leading coefficient is `n` in degree `(n²-1)/2`.
* `chart_automorphy_simplified`, `chart_value_of_multiplication`, `chart_value_tau_corrected`:
  the ORIGINAL chart consumer algebra (all Euler/sign/`p`/monomial factors kept);
  `chart_point_affine`: `v_j² ∉ q^ℤ`, so `P_j` is never the identity.

NOT machine-checked (see the report): the Tate parametrization `P(u) = (X_q(u²), Y_q(u²))` and the
multiplication theorem `C_q^(3(n²-1)) H_q(u^n) = ψ_n(P(u)) H_q(u)^(n²)` itself.  The consumer
theorem `chart_value_of_multiplication` takes that multiplication identity at the single point
`u = v_j` as an explicit, named hypothesis; it is an implication, not a proof of it.
-/

noncomputable section

namespace GateAKernels.DivisionThetaMultiplication

open Filter Topology Finset GateAKernels.Task1 GateAKernels.ThetaTriple

section Analytic

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- `D_q(t) = t θ_q(-t)`. -/
noncomputable def Dmul (q t : K) : K := t * theta q (-t)

/-- `Π_q(w) = ∏_{m≥0}(1 - q^(m+1) w)(1 - q^(m+1) w⁻¹)`. -/
noncomputable def sigmaProd (q w : K) : K := ∏' m : ℕ, (1 - q ^ (m + 1) * w) * (1 - q ^ (m + 1) * w⁻¹)

omit [IsUltrametricDist K] in
theorem multipliable_one_sub_geom (q w : K) (hq : ‖q‖ < 1) :
    Multipliable (fun m : ℕ => 1 - q ^ (m + 1) * w) := by
  have e : (fun m : ℕ => 1 - q ^ (m + 1) * w) = fun m => 1 + (-(q ^ (m + 1) * w)) := by
    funext m; ring
  rw [e]
  refine multipliable_one_add_of_summable (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => le_of_eq ?_) ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left
      (‖q‖ * ‖w‖)))
  rw [norm_neg, norm_mul, norm_pow]; ring

/-- `θ_q(-w) = C_q (1 - w⁻¹) Π_q(w)`. -/
theorem theta_neg_eq (q w : K) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hw : w ≠ 0) :
    theta q (-w) = euler q * (1 - w⁻¹) * sigmaProd q w := by
  rw [jacobi_triple_product q (-w) hq0 hq (neg_ne_zero.mpr hw)]
  have hA := multipliable_one_sub_geom q w hq
  have hB := multipliable_one_sub_geom q w⁻¹ hq
  have hB0 : Multipliable (fun m : ℕ => 1 - q ^ m * w⁻¹) := by
    have e : (fun m : ℕ => 1 - q ^ m * w⁻¹) = fun m => 1 + (-(q ^ m * w⁻¹)) := by funext m; ring
    rw [e]
    refine multipliable_one_add_of_summable (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => le_of_eq ?_) ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left
        (‖w⁻¹‖)))
    rw [norm_neg, norm_mul, norm_pow]; ring
  have h1 : ∏' m, tripleFactor q (-w) m = ∏' m, ((1 - q ^ (m + 1) * w) * (1 - q ^ m * w⁻¹)) :=
    tprod_congr fun m => by
      simp only [tripleFactor, inv_neg, mul_neg, ← sub_eq_add_neg]
  have h2 : ∏' m, ((1 - q ^ (m + 1) * w) * (1 - q ^ m * w⁻¹)) =
      (∏' m, (1 - q ^ (m + 1) * w)) * ∏' m, (1 - q ^ m * w⁻¹) := hA.tprod_mul hB0
  have h3 : ∏' m, (1 - q ^ m * w⁻¹) = (1 - w⁻¹) * ∏' m, (1 - q ^ (m + 1) * w⁻¹) := by
    rw [tprod_eq_zero_mul' (f := fun m : ℕ => 1 - q ^ m * w⁻¹) hB]; simp
  have h4 : sigmaProd q w = (∏' m, (1 - q ^ (m + 1) * w)) * ∏' m, (1 - q ^ (m + 1) * w⁻¹) := by
    unfold sigmaProd; exact Multipliable.tprod_mul hA hB
  rw [h1, h2, h3, h4]
  ring

/-- `H_q(u) = C_q (u - u⁻¹) Π_q(u²)`. -/
theorem H_eq_sigma (q u : K) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hu : u ≠ 0) :
    thetaOdd q u = euler q * (u - u⁻¹) * sigmaProd q (u ^ 2) := by
  rw [thetaOdd, theta_neg_eq q (u ^ 2) hq0 hq (pow_ne_zero _ hu)]
  field_simp

/-- `D_q(t) = C_q (t - 1) Π_q(t)`. -/
theorem D_eq_sigma (q t : K) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ht : t ≠ 0) :
    Dmul q t = euler q * (t - 1) * sigmaProd q t := by
  rw [Dmul, theta_neg_eq q t hq0 hq ht]
  field_simp

/-- `Π_q(1) = C_q²`. -/
theorem sigmaProd_one (q : K) (hq : ‖q‖ < 1) : sigmaProd q 1 = euler q ^ 2 := by
  have hA := multipliable_one_sub_geom q (1 : K) hq
  simp only [sigmaProd, inv_one, mul_one] at hA ⊢
  rw [hA.tprod_mul hA, euler, sq]

omit [CompleteSpace K] in
theorem norm_sigma_factor_sub_one (q w : K) (hq : ‖q‖ ≤ 1) (hw : ‖w‖ = 1) (m : ℕ) :
    ‖(1 - q ^ (m + 1) * w) * (1 - q ^ (m + 1) * w⁻¹) - 1‖ ≤ ‖q‖ ^ (m + 1) := by
  have ha : ‖q ^ (m + 1) * w‖ = ‖q‖ ^ (m + 1) := by rw [norm_mul, norm_pow, hw, mul_one]
  have hb : ‖q ^ (m + 1) * w⁻¹‖ = ‖q‖ ^ (m + 1) := by
    rw [norm_mul, norm_pow, norm_inv, hw, inv_one, mul_one]
  have h1 : ‖q‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
  rw [show (1 - q ^ (m + 1) * w) * (1 - q ^ (m + 1) * w⁻¹) - 1 =
    (-(q ^ (m + 1) * w) + -(q ^ (m + 1) * w⁻¹)) + (q ^ (m + 1) * w) * (q ^ (m + 1) * w⁻¹) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
  · rw [norm_neg, ha]
  · rw [norm_neg, hb]
  · rw [norm_mul, ha, hb]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) h1

/-- Continuity of `Π_q` at `w = 1` (uniform convergence on the unit ball around `1`). -/
theorem continuousAt_sigmaProd_one (q : K) (hq : ‖q‖ < 1) :
    ContinuousAt (sigmaProd q) 1 := by
  set U : Set K := Metric.ball 1 1 with hUdef
  have hU : ∀ w ∈ U, ‖w‖ = 1 := fun w hw => by
    have h1 : ‖w - 1‖ < 1 := by simpa [hUdef, dist_eq_norm] using hw
    have := norm_one_add_of_norm_lt_one h1
    simpa using this
  set a : K → ℕ → K := fun w m => (1 - q ^ (m + 1) * w) * (1 - q ^ (m + 1) * w⁻¹) - 1 with ha
  have hfac : ∀ w m, 1 + a w m = (1 - q ^ (m + 1) * w) * (1 - q ^ (m + 1) * w⁻¹) := by
    intro w m; simp only [ha]; ring
  have hsig : ∀ w, sigmaProd q w = ∏' m, (1 + a w m) := fun w => by
    simp only [hfac]; rfl
  set F : ℕ → K → K := fun N w => ∏ m ∈ range N, (1 + a w m) with hF
  have hunif : TendstoUniformlyOn F (sigmaProd q) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one hε hq
    filter_upwards [eventually_ge_atTop N0] with N hN w hw
    rw [dist_eq_norm, hsig]
    have := norm_tprod_sub_partialProd (norm_nonneg q) hq (a := a w)
      (fun m => norm_sigma_factor_sub_one q w hq.le (hU w hw) m) N
    calc _ ≤ ‖q‖ ^ (N + 1) := this
      _ ≤ ‖q‖ ^ N0 := pow_le_pow_of_le_one (norm_nonneg _) hq.le (by omega)
      _ < ε := hN0
  have hcont : ∀ N, ContinuousOn (F N) U := by
    intro N
    refine continuousOn_of_forall_continuousAt fun w hw => ?_
    have hw0 : w ≠ 0 := by intro h; have := hU w hw; rw [h, norm_zero] at this; simp at this
    simp only [hF, hfac]
    fun_prop (disch := exact hw0)
  have hc := hunif.continuousOn (Eventually.of_forall hcont).frequently
  exact hc.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

/-- **Normalization `D_q'(1) = C_q³`.** -/
theorem hasDerivAt_D_one (q : K) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasDerivAt (Dmul q) (euler q ^ 3) 1 := by
  set g : K → K := fun t => euler q * sigmaProd q t with hg
  have hgc : ContinuousAt g 1 := continuousAt_const.mul (continuousAt_sigmaProd_one q hq)
  have hg1 : g 1 = euler q ^ 3 := by simp only [hg, sigmaProd_one q hq]; ring
  have hmain : HasDerivAt (fun t => (t - 1) * g t) (g 1) 1 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hlim : Tendsto g (𝓝[≠] (1 : K)) (𝓝 (g 1)) := hgc.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t - 1 ≠ 0 := sub_ne_zero.mpr ht
    simp only [slope, vsub_eq_sub, smul_eq_mul, sub_self, zero_mul, sub_zero]
    field_simp
  rw [← hg1]
  refine hmain.congr_of_eventuallyEq ?_
  have h0 : ∀ᶠ t in 𝓝 (1 : K), t ≠ 0 := isOpen_ne.mem_nhds one_ne_zero
  filter_upwards [h0] with t ht
  rw [D_eq_sigma q t hq0 hq ht, hg]
  ring

omit [CompleteSpace K] in
/-- Automorphy of `D`: `D_q(q t) = -t⁻¹ D_q(t)`. -/
theorem D_shift (q t : K) (hq0 : q ≠ 0) (ht : t ≠ 0) : Dmul q (q * t) = -t⁻¹ * Dmul q t := by
  unfold Dmul
  rw [show -(q * t) = q * (-t) by ring, theta_shift q (-t) hq0 (neg_ne_zero.mpr ht)]
  field_simp

omit [CompleteSpace K] in
/-- One half-period step: for `p² = q`, `H_q(w / p) = -p⁻¹ w² H_q(w)`. -/
theorem H_div_p (p q w : K) (hp : p ≠ 0) (hpq : p ^ 2 = q) (hw : w ≠ 0) :
    thetaOdd q (w / p) = -p⁻¹ * w ^ 2 * thetaOdd q w := by
  have hq0 : q ≠ 0 := hpq ▸ pow_ne_zero 2 hp
  have hv : q⁻¹ * (-w ^ 2) ≠ 0 := by simp [hq0, hw]
  have h := theta_shift q (q⁻¹ * (-w ^ 2)) hq0 hv
  rw [← mul_assoc, mul_inv_cancel₀ hq0, one_mul] at h
  unfold thetaOdd
  have e : -(w / p) ^ 2 = q⁻¹ * (-w ^ 2) := by rw [← hpq]; field_simp
  rw [e]
  have h2 : theta q (q⁻¹ * -w ^ 2) = (-w ^ 2) * theta q (-w ^ 2) := by
    rw [h]; field_simp
  rw [h2]
  field_simp

omit [CompleteSpace K] in
/-- **The reused automorphy identity, proved**: `H_q(u / p^j) = (-1)^j p^(-j²) u^(2j) H_q(u)`. -/
theorem H_div_p_pow (p q u : K) (hp : p ≠ 0) (hpq : p ^ 2 = q) (hu : u ≠ 0) (j : ℕ) :
    thetaOdd q (u / p ^ j) = (-1) ^ j * (p ^ (j ^ 2))⁻¹ * u ^ (2 * j) * thetaOdd q u := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hw : u / p ^ j ≠ 0 := div_ne_zero hu (pow_ne_zero _ hp)
    rw [pow_succ, ← div_div, H_div_p p q _ hp hpq hw, ih]
    field_simp
    ring

/-! ### Original chart consumer (all factors kept)

Data: `ℓ` odd, `r^(2ℓ) = q`, `z^(2ℓ) = q`, `τ² = -1`; `r` and `z` are independent root choices.
`p = r^ℓ`, `v_j = τ^ℓ z^j`, `x_j = v_j / r^j`.  The scalar `psiVal` in
`chart_value_of_multiplication` stands for the standard value `ψ_ℓ(P_j)`, `P_j = P(v_j)`
(NOT `P(x_j)`); it enters only through the explicitly named hypothesis `hMult`. -/

omit [CompleteSpace K] in
/-- The reused automorphy identity at the chart points, proved:
`H_q(x_j^ℓ) = (-1)^j p^(-j²) (v_j^ℓ)^(2j) H_q(v_j^ℓ)`. -/
theorem chart_automorphy (q r z τ : K) (ℓ j : ℕ) (hr0 : r ≠ 0) (hz0 : z ≠ 0) (hτ : τ ^ 2 = -1)
    (hr : r ^ (2 * ℓ) = q) :
    thetaOdd q ((τ ^ ℓ * z ^ j / r ^ j) ^ ℓ) =
      (-1) ^ j * ((r ^ ℓ) ^ (j ^ 2))⁻¹ * ((τ ^ ℓ * z ^ j) ^ ℓ) ^ (2 * j) *
        thetaOdd q ((τ ^ ℓ * z ^ j) ^ ℓ) := by
  have hτ0 : τ ≠ 0 := by intro h; rw [h] at hτ; norm_num at hτ
  have hv : (τ ^ ℓ * z ^ j) ^ ℓ ≠ 0 := by simp [hτ0, hz0]
  have hp : (r ^ ℓ) ^ 2 = q := by rw [← pow_mul, mul_comm, hr]
  rw [← H_div_p_pow (r ^ ℓ) q _ (pow_ne_zero _ hr0) hp hv j]
  congr 1
  rw [div_pow, ← pow_mul, ← pow_mul, mul_comm j ℓ]

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- Exact simplification of the automorphy prefactor (uses `τ² = -1`, `ℓ` odd, `z^(2ℓ) = q`,
`r^(2ℓ) = q`): `(-1)^j p^(-j²) (v_j^ℓ)^(2j) = p^(j²)`. -/
theorem chart_prefactor (q r z τ : K) (ℓ j : ℕ) (hℓ : Odd ℓ) (hr0 : r ≠ 0) (hτ : τ ^ 2 = -1)
    (hr : r ^ (2 * ℓ) = q) (hz : z ^ (2 * ℓ) = q) :
    (-1) ^ j * ((r ^ ℓ) ^ (j ^ 2))⁻¹ * ((τ ^ ℓ * z ^ j) ^ ℓ) ^ (2 * j) = (r ^ ℓ) ^ (j ^ 2) := by
  have hτpow : τ ^ (ℓ * ℓ * (2 * j)) = (-1) ^ j := by
    rw [show ℓ * ℓ * (2 * j) = 2 * (ℓ * ℓ * j) by ring, pow_mul, hτ, pow_mul,
      (hℓ.mul hℓ).neg_one_pow]
  have hzpow : z ^ (j * ℓ * (2 * j)) = ((r ^ ℓ) ^ (j ^ 2)) ^ 2 := by
    rw [show j * ℓ * (2 * j) = (2 * ℓ) * (j ^ 2) by ring, pow_mul, hz, ← hr, ← pow_mul, ← pow_mul,
      ← pow_mul]
    ring_nf
  have hp0 : (r ^ ℓ) ^ (j ^ 2) ≠ 0 := by simp [hr0]
  have hv : ((τ ^ ℓ * z ^ j) ^ ℓ) ^ (2 * j) = τ ^ (ℓ * ℓ * (2 * j)) * z ^ (j * ℓ * (2 * j)) := by
    ring
  rw [hv, hτpow, hzpow]
  field_simp
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

omit [CompleteSpace K] in
/-- Combined chart automorphy: `H_q(x_j^ℓ) = p^(j²) H_q(v_j^ℓ)`. -/
theorem chart_automorphy_simplified (q r z τ : K) (ℓ j : ℕ) (hℓ : Odd ℓ) (hr0 : r ≠ 0)
    (hz0 : z ≠ 0) (hτ : τ ^ 2 = -1) (hr : r ^ (2 * ℓ) = q) (hz : z ^ (2 * ℓ) = q) :
    thetaOdd q ((τ ^ ℓ * z ^ j / r ^ j) ^ ℓ) = (r ^ ℓ) ^ (j ^ 2) * thetaOdd q ((τ ^ ℓ * z ^ j) ^ ℓ) := by
  rw [chart_automorphy q r z τ ℓ j hr0 hz0 hτ hr, chart_prefactor q r z τ ℓ j hℓ hr0 hτ hr hz]

omit [CompleteSpace K] in
/-- **Original chart value from the multiplication identity at `u = v_j`.**  If
`C_q^(3(ℓ²-1)) H_q(v_j^ℓ) = ψ_ℓ(P_j) H_q(v_j)^(ℓ²)` (hypothesis `hMult`, the multiplication theorem
at the single point `v_j`; `psiVal` denotes `ψ_ℓ(P_j)`), then, keeping every factor,
`C_q^(3(ℓ²-1)) H_q(x_j^ℓ) = (-1)^j p^(-j²) (v_j^ℓ)^(2j) ψ_ℓ(P_j) H_q(v_j)^(ℓ²)
                         = p^(j²) ψ_ℓ(P_j) H_q(v_j)^(ℓ²)`. -/
theorem chart_value_of_multiplication (q r z τ psiVal : K) (ℓ j : ℕ) (hℓ : Odd ℓ) (hr0 : r ≠ 0)
    (hz0 : z ≠ 0) (hτ : τ ^ 2 = -1) (hr : r ^ (2 * ℓ) = q) (hz : z ^ (2 * ℓ) = q)
    (hMult : euler q ^ (3 * (ℓ ^ 2 - 1)) * thetaOdd q ((τ ^ ℓ * z ^ j) ^ ℓ) =
      psiVal * thetaOdd q (τ ^ ℓ * z ^ j) ^ (ℓ ^ 2)) :
    euler q ^ (3 * (ℓ ^ 2 - 1)) * thetaOdd q ((τ ^ ℓ * z ^ j / r ^ j) ^ ℓ) =
        (-1) ^ j * ((r ^ ℓ) ^ (j ^ 2))⁻¹ * ((τ ^ ℓ * z ^ j) ^ ℓ) ^ (2 * j) *
          (psiVal * thetaOdd q (τ ^ ℓ * z ^ j) ^ (ℓ ^ 2)) ∧
      euler q ^ (3 * (ℓ ^ 2 - 1)) * thetaOdd q ((τ ^ ℓ * z ^ j / r ^ j) ^ ℓ) =
        (r ^ ℓ) ^ (j ^ 2) * (psiVal * thetaOdd q (τ ^ ℓ * z ^ j) ^ (ℓ ^ 2)) := by
  have h1 := chart_automorphy q r z τ ℓ j hr0 hz0 hτ hr
  have h2 := chart_prefactor q r z τ ℓ j hℓ hr0 hτ hr hz
  refine ⟨?_, ?_⟩
  · rw [h1, ← hMult]; ring
  · rw [chart_automorphy_simplified q r z τ ℓ j hℓ hr0 hz0 hτ hr hz, ← hMult]; ring

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- The half-period discrepancy `ε = p / z^ℓ = r^ℓ / z^ℓ` satisfies `ε² = 1`; it is NOT set to `1`. -/
theorem halfPeriod_sign_sq (q r z : K) (ℓ : ℕ) (hz0 : z ≠ 0) (hr : r ^ (2 * ℓ) = q)
    (hz : z ^ (2 * ℓ) = q) : (r ^ ℓ / z ^ ℓ) ^ 2 = 1 := by
  rw [div_pow, ← pow_mul, ← pow_mul, mul_comm ℓ 2, hr, hz, div_self]
  rw [← hz]; exact pow_ne_zero _ hz0

omit [CompleteSpace K] in
/-- **Tau-frame corrected chart value.**  With the separately derived correction
`(-1)^j (τAt₀/τAt_j)^ℓ = q^j z^(-ℓ j²)` (hypothesis `hcorr`, `R` standing for `(τAt₀/τAt_j)^ℓ`)
and the multiplication identity at `v_j` (`hMult`):
`(-1)^j R · C_q^(3(ℓ²-1)) H_q(x_j^ℓ) = q^j ε^(j²) ψ_ℓ(P_j) H_q(v_j)^(ℓ²)`, `ε = r^ℓ/z^ℓ`,
and `ε^(j²) = ε^j`.  The residual `q^j` and the sign `ε^j` are kept. -/
theorem chart_value_tau_corrected (q r z τ psiVal R : K) (ℓ j : ℕ) (hℓ : Odd ℓ) (hr0 : r ≠ 0)
    (hz0 : z ≠ 0) (hτ : τ ^ 2 = -1) (hr : r ^ (2 * ℓ) = q) (hz : z ^ (2 * ℓ) = q)
    (hMult : euler q ^ (3 * (ℓ ^ 2 - 1)) * thetaOdd q ((τ ^ ℓ * z ^ j) ^ ℓ) =
      psiVal * thetaOdd q (τ ^ ℓ * z ^ j) ^ (ℓ ^ 2))
    (hcorr : (-1) ^ j * R = q ^ j * ((z ^ ℓ) ^ (j ^ 2))⁻¹) :
    (-1) ^ j * R * (euler q ^ (3 * (ℓ ^ 2 - 1)) * thetaOdd q ((τ ^ ℓ * z ^ j / r ^ j) ^ ℓ)) =
        q ^ j * (r ^ ℓ / z ^ ℓ) ^ (j ^ 2) * psiVal * thetaOdd q (τ ^ ℓ * z ^ j) ^ (ℓ ^ 2) ∧
      (r ^ ℓ / z ^ ℓ) ^ (j ^ 2) = (r ^ ℓ / z ^ ℓ) ^ j := by
  refine ⟨?_, ?_⟩
  · rw [(chart_value_of_multiplication q r z τ psiVal ℓ j hℓ hr0 hz0 hτ hr hz hMult).2, hcorr,
      div_pow]
    field_simp
  · have hε := halfPeriod_sign_sq q r z ℓ hz0 hr hz
    obtain ⟨k, hk⟩ := Nat.even_or_odd' j
    rcases hk with rfl | rfl
    · rw [show (2 * k) ^ 2 = 2 * (2 * k ^ 2) by ring, pow_mul, hε, one_pow, pow_mul, hε, one_pow]
    · rw [show (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 by ring, pow_succ, pow_mul, hε,
        one_pow, pow_succ, pow_mul, hε, one_pow]

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- The marked chart points are never the identity: `v_j² ∉ q^ℤ`, so `P_j = P(v_j)` is an affine
point and the multiplication theorem applies at `u = v_j` (needs only `2 ≠ 0`, `0 < ‖z‖ < 1`). -/
theorem chart_point_affine (q z τ : K) (ℓ j : ℕ) (hℓ : Odd ℓ) (h2 : (2 : K) ≠ 0) (hz0 : z ≠ 0)
    (hz1 : ‖z‖ < 1) (hτ : τ ^ 2 = -1) (hz : z ^ (2 * ℓ) = q) (k : ℤ) :
    (τ ^ ℓ * z ^ j) ^ 2 ≠ q ^ k := by
  intro h
  have hv : (τ ^ ℓ * z ^ j) ^ 2 = -(z ^ ((2 * j : ℕ) : ℤ)) := by
    rw [mul_pow, ← pow_mul, mul_comm ℓ 2, pow_mul, hτ, hℓ.neg_one_pow, zpow_natCast, ← pow_mul,
      mul_comm j 2]
    ring
  have hq : q ^ k = z ^ (((2 * ℓ : ℕ) : ℤ) * k) := by rw [zpow_mul, zpow_natCast, hz]
  rw [hv, hq] at h
  have hn : ‖z‖ ^ ((2 * j : ℕ) : ℤ) = ‖z‖ ^ (((2 * ℓ : ℕ) : ℤ) * k) := by
    rw [← norm_zpow, ← norm_zpow, ← h, norm_neg]
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have he := zpow_right_injective₀ hpos hz1.ne hn
  rw [← he] at h
  have hX : z ^ ((2 * j : ℕ) : ℤ) ≠ 0 := zpow_ne_zero _ hz0
  apply hX
  have : (2 : K) * z ^ ((2 * j : ℕ) : ℤ) = 0 := by linear_combination -h
  exact (mul_eq_zero.mp this).resolve_left h2

end Analytic

/-! ### Compatibility with Mathlib's literal standard division polynomials -/

section DivisionPolynomial

open Polynomial

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

/-- `ψ₂(x, y) = 2y + a₁x + a₃` (so `2Y + X` for the pinned Tate curve, `a₁ = 1`, `a₃ = 0`). -/
theorem psi_two_eval (x y : F) : (W.ψ 2).evalEval x y = 2 * y + W.a₁ * x + W.a₃ := by
  rw [WeierstrassCurve.ψ_two, WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY]

/-- At any affine point of the curve, the literal bivariate odd division polynomial `ψ_n`
evaluates to the univariate `preΨ_n(x)`. -/
theorem psi_odd_eval_on_curve {x y : F} (h : W.toAffine.Equation x y) {n : ℤ} (hn : Odd n) :
    (W.ψ n).evalEval x y = (W.preΨ n).eval x := by
  have hmk := WeierstrassCurve.Affine.CoordinateRing.mk_ψ W n
  rw [AdjoinRoot.mk_eq_mk] at hmk
  obtain ⟨c, hc⟩ := hmk
  have h1 : (W.ψ n - W.Ψ n).evalEval x y = 0 := by
    rw [hc, Polynomial.evalEval_mul]
    rw [WeierstrassCurve.Affine.Equation] at h
    rw [h, zero_mul]
  have h2 : (W.Ψ n).evalEval x y = (W.preΨ n).eval x := by
    simp [WeierstrassCurve.Ψ, Int.not_even_iff_odd.mpr hn, Polynomial.evalEval]
  rw [Polynomial.evalEval_sub, sub_eq_zero] at h1
  rw [h1, h2]

/-- Leading coefficient `n` of the odd division polynomial (in `x`), when `n ≠ 0` in `F`. -/
theorem leadingCoeff_preΨ_odd {n : ℤ} (hn : Odd n) (h : (n : F) ≠ 0) :
    (W.preΨ n).leadingCoeff = n := by
  rw [W.leadingCoeff_preΨ h, if_neg (Int.not_even_iff_odd.mpr hn)]

/-- Degree `(n² - 1)/2` of the odd division polynomial (in `x`), when `n ≠ 0` in `F`. -/
theorem natDegree_preΨ_odd {n : ℤ} (hn : Odd n) (h : (n : F) ≠ 0) :
    (W.preΨ n).natDegree = (n.natAbs ^ 2 - 1) / 2 := by
  rw [W.natDegree_preΨ h, if_neg (Int.not_even_iff_odd.mpr hn)]

end DivisionPolynomial

end GateAKernels.DivisionThetaMultiplication

-- Declaration audits for the local pinned-4.32 port.
#print axioms GateAKernels.DivisionThetaMultiplication.Dmul
#print axioms GateAKernels.DivisionThetaMultiplication.sigmaProd
#print axioms GateAKernels.DivisionThetaMultiplication.multipliable_one_sub_geom
#print axioms GateAKernels.DivisionThetaMultiplication.theta_neg_eq
#print axioms GateAKernels.DivisionThetaMultiplication.H_eq_sigma
#print axioms GateAKernels.DivisionThetaMultiplication.D_eq_sigma
#print axioms GateAKernels.DivisionThetaMultiplication.sigmaProd_one
#print axioms GateAKernels.DivisionThetaMultiplication.norm_sigma_factor_sub_one
#print axioms GateAKernels.DivisionThetaMultiplication.continuousAt_sigmaProd_one
#print axioms GateAKernels.DivisionThetaMultiplication.hasDerivAt_D_one
#print axioms GateAKernels.DivisionThetaMultiplication.D_shift
#print axioms GateAKernels.DivisionThetaMultiplication.H_div_p
#print axioms GateAKernels.DivisionThetaMultiplication.H_div_p_pow
#print axioms GateAKernels.DivisionThetaMultiplication.chart_automorphy
#print axioms GateAKernels.DivisionThetaMultiplication.chart_prefactor
#print axioms GateAKernels.DivisionThetaMultiplication.chart_automorphy_simplified
#print axioms GateAKernels.DivisionThetaMultiplication.chart_value_of_multiplication
#print axioms GateAKernels.DivisionThetaMultiplication.halfPeriod_sign_sq
#print axioms GateAKernels.DivisionThetaMultiplication.chart_value_tau_corrected
#print axioms GateAKernels.DivisionThetaMultiplication.chart_point_affine
#print axioms GateAKernels.DivisionThetaMultiplication.psi_two_eval
#print axioms GateAKernels.DivisionThetaMultiplication.psi_odd_eval_on_curve
#print axioms GateAKernels.DivisionThetaMultiplication.leadingCoeff_preΨ_odd
#print axioms GateAKernels.DivisionThetaMultiplication.natDegree_preΨ_odd
