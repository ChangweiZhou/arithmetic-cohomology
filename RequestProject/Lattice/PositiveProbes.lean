module

public import Mathlib

/-!
# Positivity probes (P.01, P.02, P.03, P.05, P.07, P.08, P.12)

Conditional and algebraic formal versions of the "positive probes" chapter.

* **P.01**: from Riemann–Roch `h⁰ - h¹ = n d + χ` and the three degree cases of the proof, the
  normalized slopes are `max(0, d)` and `max(0, -d)`.
* **P.02**: the strict component Serre criterion, from ampleness vanishing, P.01 and the
  finite-order argument in degree zero.
* **P.03**: the normalization-sequence computation `H¹(Y, Lⁿ) ≅ H¹(V, Tⁿ)`.
* **P.05**: the derivative of the Deligne anomaly and the fact that a continuous density is
  nonnegative iff it integrates nonnegatively against all nonnegative smooth bumps.
* **P.07**: supremum norms only see the plurisubharmonic envelope.
* **P.08**: the recognition theorem, as a statement about the defining clauses.
* **P.12**: the effective-section intersection test.
-/

@[expose] public section

noncomputable section

open Real Filter Topology MeasureTheory

namespace ArithCoh

/-! ## P.01 -/

lemma tendsto_bounded_div_nat {u : ℕ → ℝ} {B : ℝ} (hu : ∀ n, |u n| ≤ B) :
    Tendsto (fun n : ℕ => u n / n) atTop (𝓝 0) := by
  have hB : Tendsto (fun n : ℕ => B / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat B
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) hB
  show |u n / n| ≤ B / n
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (hu n) (Nat.cast_nonneg n)

lemma tendsto_linear_div_nat (d χ : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) * d + χ) / n) atTop (𝓝 d) := by
  have h : Tendsto (fun n : ℕ => d + χ / (n : ℝ)) atTop (𝓝 (d + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat χ)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- **P.01 (component degree from coherent slopes).** Let `h⁰(n), h¹(n)` be the dimensions of
`H⁰, H¹(Ṽ, (ν^*L)ⁿ)`, satisfying Riemann–Roch `h⁰ - h¹ = n d + χ`. Assume the three facts of
the proof: if `d < 0` there are no nonzero sections for `n ≥ 1`; if `d > 0` then `h¹` vanishes
eventually (Serre duality); if `d = 0` then `h⁰` is bounded. Then
`h⁰(n)/n → max(0, d)` and `h¹(n)/n → max(0, -d)`. -/
theorem vertical_slope {d χ : ℤ} (h0 h1 : ℕ → ℕ)
    (hRR : ∀ n : ℕ, (h0 n : ℤ) - h1 n = n * d + χ)
    (hneg : d < 0 → ∀ n, 1 ≤ n → h0 n = 0)
    (hpos : 0 < d → ∀ᶠ n in atTop, h1 n = 0)
    (hzero : d = 0 → ∃ B : ℕ, ∀ n, h0 n ≤ B) :
    Tendsto (fun n : ℕ => (h0 n : ℝ) / n) atTop (𝓝 (max 0 (d : ℝ))) ∧
      Tendsto (fun n : ℕ => (h1 n : ℝ) / n) atTop (𝓝 (max 0 (-(d : ℝ)))) := by
  have hRR' : ∀ n : ℕ, (h0 n : ℝ) - h1 n = n * d + χ := fun n => by exact_mod_cast hRR n
  rcases lt_trichotomy d 0 with hd | hd | hd
  · have hdR : (d : ℝ) < 0 := by exact_mod_cast hd
    rw [max_eq_left hdR.le, max_eq_right (by linarith)]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [hneg hd n hn]
    · refine (tendsto_linear_div_nat (-(d : ℝ)) (-(χ : ℝ))).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have := hRR' n
      rw [hneg hd n hn] at this
      push_cast at this
      congr 1
      linarith
  · subst hd
    obtain ⟨B, hB⟩ := hzero rfl
    simp only [Int.cast_zero, max_self, neg_zero]
    constructor
    · refine tendsto_bounded_div_nat (B := B) (fun n => ?_)
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hB n
    · refine tendsto_bounded_div_nat (B := B + |(χ : ℝ)|) (fun n => ?_)
      have := hRR' n
      simp only [Int.cast_zero, mul_zero, zero_add] at this
      have h1 : (h1 n : ℝ) = h0 n - χ := by linarith
      rw [h1]
      have : (h0 n : ℝ) ≤ B := by exact_mod_cast hB n
      have : (0 : ℝ) ≤ h0 n := Nat.cast_nonneg _
      calc |(h0 n : ℝ) - χ| ≤ |(h0 n : ℝ)| + |(χ : ℝ)| := abs_sub _ _
        _ ≤ B + |(χ : ℝ)| := by rw [abs_of_nonneg this]; linarith
  · have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    rw [max_eq_right hdR.le, max_eq_left (by linarith)]
    constructor
    · refine (tendsto_linear_div_nat (d : ℝ) (χ : ℝ)).congr' ?_
      filter_upwards [hpos hd] with n hn
      have := hRR' n
      rw [hn] at this
      push_cast at this
      congr 1
      linarith
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hpos hd] with n hn
      simp [hn]

/-- **P.01 (consequence).** Under the hypotheses of `vertical_slope`, the vertical degree is
nonnegative iff the normalized first-cohomology slope vanishes. -/
theorem vertical_nonneg_iff_slope_zero {d : ℤ} :
    0 ≤ d ↔ max 0 (-(d : ℝ)) = 0 := by
  constructor
  · intro h
    have : (0 : ℝ) ≤ d := by exact_mod_cast h
    exact max_eq_left (by linarith)
  · intro h
    have : -(d : ℝ) ≤ 0 := by rw [← h]; exact le_max_right _ _
    exact_mod_cast (show (0 : ℝ) ≤ d by linarith)

/-! ## P.02 -/

/-- **P.02 (strict component Serre criterion, conditional form).** Let `h1 G n` be the dimension
of `H¹(Ṽ, G ⊗ Nⁿ)` for coherent sheaves `G`, where `N` has degree `d`. Assume:
* (ampleness) if `d > 0`, then `H¹(G ⊗ Nⁿ) = 0` eventually for every `G` (Serre vanishing);
* (P.01) for the structure sheaf `O`, `h1 O n / n → max(0, -d)`;
* (degree zero) if `d = 0`, then `N` has finite order `k ≥ 1` and `H¹(ω ⊗ N^{kj}) ≠ 0` for all `j`.
Then `d > 0` iff `H¹(G ⊗ Nⁿ)` vanishes eventually for every coherent `G`. -/
theorem component_serre {Coh : Type*} (h1 : Coh → ℕ → ℕ) (O ω : Coh) {d : ℤ}
    (hample : 0 < d → ∀ G, ∀ᶠ n in atTop, h1 G n = 0)
    (hslope : Tendsto (fun n : ℕ => (h1 O n : ℝ) / n) atTop (𝓝 (max 0 (-(d : ℝ)))))
    (hzero : d = 0 → ∃ k : ℕ, 1 ≤ k ∧ ∀ j : ℕ, h1 ω (k * j) ≠ 0) :
    0 < d ↔ ∀ G, ∀ᶠ n in atTop, h1 G n = 0 := by
  refine ⟨hample, fun hvan => ?_⟩
  by_contra hd
  push_neg at hd
  rcases hd.lt_or_eq with hd | hd
  · have hlim : Tendsto (fun n : ℕ => (h1 O n : ℝ) / n) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hvan O] with n hn
      simp [hn]
    have := tendsto_nhds_unique hslope hlim
    have hdR : (d : ℝ) < 0 := by exact_mod_cast hd
    have : (0 : ℝ) < max 0 (-(d : ℝ)) := lt_max_of_lt_right (by linarith)
    linarith
  · obtain ⟨k, hk, hne⟩ := hzero hd
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hvan ω)
    exact hne N (hN (k * N) (Nat.le_mul_of_pos_left N hk))

/-! ## P.03 -/

/-- **P.03 (a nef fibre with persistent cohomology, cohomological core).** Consider the tail
`H⁰(V,Tⁿ) × H⁰(E,O(n)) →β k →δ H¹(Y,Lⁿ) →γ H¹(V,Tⁿ) × H¹(E,O(n)) → 0` of the long exact sequence
of `0 → Lⁿ → Tⁿ ⊕ O_E(n) → k → 0`. If evaluation from `H⁰(E, O(n))` onto the node is surjective
and `H¹(E, O(n)) = 0`, then `H¹(Y, Lⁿ) ≅ H¹(V, Tⁿ)` via the first component of `γ`. -/
theorem nodal_h1_iso {k H0V H0E H1Y H1V H1E : Type*} [Field k]
    [AddCommGroup H0V] [Module k H0V] [AddCommGroup H0E] [Module k H0E]
    [AddCommGroup H1Y] [Module k H1Y] [AddCommGroup H1V] [Module k H1V]
    [AddCommGroup H1E] [Module k H1E]
    (β : H0V × H0E →ₗ[k] k) (δ : k →ₗ[k] H1Y) (γ : H1Y →ₗ[k] H1V × H1E)
    (hexk : LinearMap.ker δ = LinearMap.range β)
    (hexY : LinearMap.ker γ = LinearMap.range δ)
    (hγ : Function.Surjective γ)
    (heval : ∀ c : k, ∃ e : H0E, β (0, e) = c)
    (hE : Subsingleton H1E) :
    Function.Bijective (LinearMap.fst k H1V H1E ∘ₗ γ) := by
  have hδ : δ = 0 := by
    ext
    have : (1 : k) ∈ LinearMap.ker δ := by
      rw [hexk]; obtain ⟨e, he⟩ := heval 1; exact ⟨_, he⟩
    simpa using this
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have : γ x = 0 := by
      ext
      · simpa using hx
      · exact Subsingleton.elim _ _
    have : x ∈ LinearMap.range δ := by rw [← hexY]; exact this
    rw [hδ] at this
    simpa using this
  · intro y
    obtain ⟨x, hx⟩ := hγ (y, 0)
    exact ⟨x, by simp [hx]⟩

/-! ## P.05 -/

/-- **P.05 (exact smooth curvature response, differentiation step).** If the Deligne anomaly
gives `log(‖·‖_t/‖·‖_0) = -2t ∫φ c₁(L̄) - t² ∫ φ dd^c φ` (with `I = ∫φ c₁(L̄)` and
`J = ∫φ dd^cφ`), then the raw response `-½ d/dt|₀` equals `I`. -/
theorem curvature_response (I J : ℝ) :
    HasDerivAt (fun t : ℝ => -2 * t * I - t ^ 2 * J) (-2 * I) 0 ∧ -1 / 2 * (-2 * I) = I := by
  refine ⟨?_, by ring⟩
  have h1 : HasDerivAt (fun t : ℝ => -2 * t * I) (-2 * 1 * I) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul (-2)).mul_const I
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * J) (↑2 * (0 : ℝ) ^ (2 - 1) * 1 * J) 0 :=
    ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const J
  convert h1.sub h2 using 1; simp

/-- **P.05 (sign detection).** A continuous density `f` on a finite-dimensional real inner
product space is nonnegative iff `∫ φ f ≥ 0` for every nonnegative smooth compactly supported
test function `φ`. (A negative value gives a negative density on a small ball, detected by a
bump function supported there.) -/
theorem nonneg_iff_forall_bump {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → ℝ} (hf : Continuous f) :
    (∀ x, 0 ≤ f x) ↔ ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x, φ x * f x ∂μ := by
  constructor
  · intro h φ _ _ hφ
    exact integral_nonneg fun x => mul_nonneg (hφ x) (h x)
  · intro h x0
    by_contra hneg
    push_neg at hneg
    obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ y ∈ Metric.ball x0 r, f y < 0 := by
      have : f ⁻¹' Set.Iio 0 ∈ 𝓝 x0 := hf.continuousAt.preimage_mem_nhds (Iio_mem_nhds hneg)
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 this
      exact ⟨r, hr, fun y hy => hsub hy⟩
    let b : ContDiffBump x0 := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    have hsupp : Function.support (fun x => -(b x * f x)) = Metric.ball x0 r := by
      ext y
      simp only [Function.mem_support, ne_eq, neg_eq_zero, mul_eq_zero, not_or]
      constructor
      · intro ⟨hb, _⟩
        have : y ∈ Function.support b := hb
        rwa [b.support_eq] at this
      · intro hy
        refine ⟨?_, (hball y hy).ne⟩
        have : y ∈ Function.support b := by rw [b.support_eq]; exact hy
        exact this
    have hint : Integrable (fun x => -(b x * f x)) μ := by
      refine (Continuous.integrable_of_hasCompactSupport ?_ ?_)
      · exact ((b.continuous).mul hf).neg
      · exact (b.hasCompactSupport.mul_right).neg
    have hpos : 0 < ∫ x, -(b x * f x) ∂μ := by
      rw [integral_pos_iff_support_of_nonneg _ hint, hsupp]
      · exact Metric.measure_ball_pos μ x0 hr
      · intro y
        simp only [Pi.zero_apply, Left.nonneg_neg_iff]
        by_cases hy : y ∈ Metric.ball x0 r
        · exact mul_nonpos_of_nonneg_of_nonpos b.nonneg (hball y hy).le
        · have : b y = 0 := by
            rw [← Function.notMem_support, b.support_eq]; exact hy
          simp [this]
    have := h b (b.contDiff (n := (⊤ : ℕ∞))) b.hasCompactSupport (fun _ => b.nonneg)
    rw [integral_neg] at hpos
    linarith

/-! ## P.07 -/

/-- **P.07 (supremum norms see a plurisubharmonic envelope).** Let `a = |s| ≥ 0` be the pointwise
absolute value of a section of `Lⁿ` (in a local frame), `φ` a weight and `Pφ ≤ φ` its envelope.
Envelope property for the singular plurisubharmonic weights `n⁻¹ log(|s|/c)`: whenever
`|s| ≤ c e^{nφ}` for a constant `c > 0`, also `|s| ≤ c e^{nPφ}`. Then
`sup |s| e^{-nφ} = sup |s| e^{-nPφ}`. -/
theorem sup_norm_envelope {X : Type*} [Nonempty X] (a φ Pφ : X → ℝ) (n : ℝ)
    (ha : ∀ x, 0 ≤ a x) (hP : ∀ x, Pφ x ≤ φ x) (hn : 0 ≤ n)
    (henv : ∀ c > 0, (∀ x, a x ≤ c * exp (n * φ x)) → ∀ x, a x ≤ c * exp (n * Pφ x))
    (hbdd : BddAbove (Set.range fun x => a x * exp (-(n * φ x)))) :
    (⨆ x, a x * exp (-(n * φ x))) = ⨆ x, a x * exp (-(n * Pφ x)) := by
  set c := ⨆ x, a x * exp (-(n * φ x))
  have hle : ∀ x, a x * exp (-(n * φ x)) ≤ c := fun x => le_ciSup hbdd x
  have hkey : ∀ x, a x * exp (-(n * Pφ x)) ≤ c := by
    intro x
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hc0 : 0 ≤ c := le_trans (mul_nonneg (ha x) (exp_pos _).le) (hle x)
    have hbound : ∀ y, a y ≤ (c + ε / 2) * exp (n * φ y) := by
      intro y
      have := hle y
      have h2 : a y = a y * exp (-(n * φ y)) * exp (n * φ y) := by
        rw [mul_assoc, ← exp_add]; simp
      rw [h2]
      exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    have := henv (c + ε / 2) (by linarith) hbound x
    calc a x * exp (-(n * Pφ x)) ≤ (c + ε / 2) * exp (n * Pφ x) * exp (-(n * Pφ x)) :=
          mul_le_mul_of_nonneg_right this (exp_pos _).le
      _ = c + ε / 2 := by rw [mul_assoc, ← exp_add]; simp
      _ < c + ε := by linarith
  have hbdd' : BddAbove (Set.range fun x => a x * exp (-(n * Pφ x))) :=
    ⟨c, by rintro _ ⟨x, rfl⟩; exact hkey x⟩
  refine le_antisymm (ciSup_mono hbdd' fun x => ?_) (ciSup_le hkey)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [hP x])) (ha x)

/-! ## P.08 -/

/-- Fixed-model nefness: nonnegative curvature at every embedding, nonnegative degree on every
vertical component, and nonnegative height at every algebraic point. -/
def FixedModelNef {Emb X Comp Pt : Type*} (c₁ : Emb → X → ℝ) (dV : Comp → ℝ) (h : Pt → ℝ) :
    Prop :=
  (∀ σ x, 0 ≤ c₁ σ x) ∧ (∀ V, 0 ≤ dV V) ∧ (∀ P, 0 ≤ h P)

/-- Strict positivity: relative semipositivity, generic ampleness (positive generic degree) and
a positive uniform margin `inf_P h(P) > 0` (stated as a uniform positive lower bound). -/
def StrictPositive {Emb X Comp Pt : Type*} (degK : ℝ) (c₁ : Emb → X → ℝ) (dV : Comp → ℝ)
    (h : Pt → ℝ) : Prop :=
  (∀ σ x, 0 ≤ c₁ σ x) ∧ (∀ V, 0 ≤ dV V) ∧ 0 < degK ∧ ∃ ε > 0, ∀ P, ε ≤ h P

/-- **P.08 (fixed-model smooth recognition).** Suppose the vertical slopes satisfy P.01
(`slope_V = max(0, -d_V)`), the curvature responses detect the curvature sign (P.05), and the
horizontal theta slopes equal the heights (P.04). Then nefness and strict positivity are
determined by the observables `(deg L_K, slope_V, R_σ(φ), η_P)`. -/
theorem recognition {Emb X Comp Pt : Type*} (degK : ℝ) (c₁ : Emb → X → ℝ) (dV : Comp → ℝ)
    (h : Pt → ℝ) (slope : Comp → ℝ) (R : Emb → (X → ℝ) → ℝ) (Test : Set (X → ℝ))
    (η : Pt → ℝ)
    (hslope : ∀ V, slope V = max 0 (-dV V))
    (hcurv : ∀ σ, (∀ x, 0 ≤ c₁ σ x) ↔ ∀ φ ∈ Test, (∀ x, 0 ≤ φ x) → 0 ≤ R σ φ)
    (hη : ∀ P, η P = h P) :
    (FixedModelNef c₁ dV h ↔
      (∀ σ, ∀ φ ∈ Test, (∀ x, 0 ≤ φ x) → 0 ≤ R σ φ) ∧ (∀ V, slope V = 0) ∧ (∀ P, 0 ≤ η P)) ∧
    (StrictPositive degK c₁ dV h ↔
      (∀ σ, ∀ φ ∈ Test, (∀ x, 0 ≤ φ x) → 0 ≤ R σ φ) ∧ (∀ V, slope V = 0) ∧ 0 < degK ∧
        ∃ ε > 0, ∀ P, ε ≤ η P) := by
  have hV : ∀ V, 0 ≤ dV V ↔ slope V = 0 := by
    intro V
    rw [hslope]
    constructor
    · intro h; exact max_eq_left (by linarith)
    · intro h'
      have : -dV V ≤ 0 := by rw [← h']; exact le_max_right _ _
      linarith
  have hC : (∀ σ x, 0 ≤ c₁ σ x) ↔ ∀ σ, ∀ φ ∈ Test, (∀ x, 0 ≤ φ x) → 0 ≤ R σ φ :=
    forall_congr' hcurv
  simp only [FixedModelNef, StrictPositive, hC, forall_congr' hV, hη]
  exact ⟨trivial, trivial⟩

/-! ## P.12 -/

/-- **P.12 (effective-section intersection test).** Let `L̄` be fixed-model nef and `s` a nonzero
integral section of `M̄` with `‖s‖_sup ≤ 1`. Write `div s = ∑ nᵢ Dᵢ` with `nᵢ ≥ 0`, where each
horizontal or vertical component has `L̄`-degree `degᵢ ≥ 0`, and let `μ_σ` be the (positive)
curvature measures of `L̄`. If the intersection formula
`L̄·M̄ = ∑ nᵢ degᵢ - ∑_σ ∫ log‖s‖_σ dμ_σ` holds, where `log‖s‖_σ ≤ 0`, then `L̄·M̄ ≥ 0`. -/
theorem effective_intersection {ι Emb : Type*} [Fintype ι] [Fintype Emb] {X : Type*}
    [MeasurableSpace X] (μ : Emb → Measure X) (n deg : ι → ℝ) (logs : Emb → X → ℝ)
    (hn : ∀ i, 0 ≤ n i) (hdeg : ∀ i, 0 ≤ deg i) (hlog : ∀ σ x, logs σ x ≤ 0) {LM : ℝ}
    (hformula : LM = ∑ i, n i * deg i - ∑ σ, ∫ x, logs σ x ∂(μ σ)) : 0 ≤ LM := by
  rw [hformula]
  have h1 : 0 ≤ ∑ i, n i * deg i := Finset.sum_nonneg fun i _ => mul_nonneg (hn i) (hdeg i)
  have h2 : ∑ σ, ∫ x, logs σ x ∂(μ σ) ≤ 0 :=
    Finset.sum_nonpos fun σ _ => integral_nonpos fun x => hlog σ x
  linarith

/-- **P.12 (limit form).** If `n L̄·M̄ + L̄·Ā ≥ 0` for all sufficiently large `n`, then
`L̄·M̄ ≥ 0`. -/
theorem intersection_nonneg_of_eventually {LM LA : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, 0 ≤ n * LM + LA) : 0 ≤ LM := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨m, hm⟩ := exists_nat_gt (LA / (-LM))
  have hLM : 0 < -LM := by linarith
  have := hN (max N m) (le_max_left _ _)
  have hmax : (m : ℝ) ≤ (max N m : ℕ) := by exact_mod_cast le_max_right N m
  have : LA / (-LM) < (max N m : ℕ) := lt_of_lt_of_le hm hmax
  rw [div_lt_iff₀ hLM] at this
  nlinarith

end ArithCoh
