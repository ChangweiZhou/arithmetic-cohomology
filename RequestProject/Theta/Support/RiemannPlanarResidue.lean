module

public import RequestProject.Archimedean.ComplexFibreAnalyticRRLocal
public import RequestProject.Archimedean.ChartHolomorphicTestStokes

/-!
# Riemann's theorem, layer R3: the planar residue calculus with cutoffs

Plan step R3 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`). The contour integrals of the classical
proof are replaced by integrals against `∂̄χ` for a test function `χ` equal to `1` near the poles.

* `integrable_localDbar_mul`: `∂̄χ · g` is integrable for `g` continuous on the domain of `χ`;
* `exists_analyticOnNhd_update`: removable singularities at finitely many points;
* `integral_localDbar_mul_inv_sub`: `∫ ∂̄χ · (z − a)⁻¹ = −π` if `χ = 1` near `a` (Cauchy–Pompeiu);
* **`integral_localDbar_mul_logDeriv`** (argument principle with weight, cutoff form): if the zeros
  of `f` in the domain lie in `P` and `χ = 1` near `P`, then
  `∫ ∂̄χ · h f′/f = −π Σ_{a ∈ P} ord_a(f) h(a)`.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory TopologicalSpace
open scoped Topology Distributions

namespace ArithCoh.Theta

open ArithCoh.Archimedean (localDbar)

variable {Ω₀ : Opens ℂ}

/-- `∂̄χ · g` is integrable when `g` is continuous on the domain of the test function `χ`. -/
theorem integrable_localDbar_mul (χ : 𝓓(Ω₀, ℂ)) {g : ℂ → ℂ} (hg : ContinuousOn g Ω₀) :
    Integrable fun z => localDbar χ z * g z := by
  have hd : Continuous (localDbar χ) :=
    (ArithCoh.Archimedean.chartDbar Ω₀ χ).contDiff.continuous
  have hsupp : tsupport (localDbar χ) ⊆ Ω₀ :=
    (ArithCoh.Archimedean.chartDbar_support Ω₀ χ).trans χ.tsupport_subset
  have hc : Continuous fun z => localDbar χ z * g z := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ (Ω₀ : Set ℂ)
    · exact hd.continuousAt.mul (hg.continuousAt (Ω₀.isOpen.mem_nhds hz))
    · have hz' : z ∉ tsupport (localDbar χ) := fun h => hz (hsupp h)
      have h0 : (fun z => localDbar χ z * g z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz'] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
      exact (continuousAt_const).congr h0.symm
  refine hc.integrable_of_hasCompactSupport ?_
  exact ((ArithCoh.Archimedean.chartDbar Ω₀ χ).hasCompactSupport).mul_right

/-- **Removable singularities at finitely many points.** -/
theorem exists_analyticOnNhd_update {U : Set ℂ} (P : Finset ℂ) {F : ℂ → ℂ}
    (hF : ∀ w ∈ U, w ∉ P → AnalyticAt ℂ F w)
    (hP : ∀ a ∈ P, ∃ H : ℂ → ℂ, AnalyticAt ℂ H a ∧ F =ᶠ[𝓝[≠] a] H) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧ ∀ w, w ∉ P → G w = F w := by
  classical
  choose! H hH hFH using hP
  refine ⟨fun z => if z ∈ P then H z z else F z, fun w hw => ?_, fun w hw => by simp [hw]⟩
  by_cases hwP : w ∈ P
  · refine (hH w hwP).congr ?_
    have h1 : ∀ᶠ z in 𝓝 w, z ∉ (P.erase w : Set ℂ) :=
      (P.erase w).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    have h2 := eventually_nhdsWithin_iff.1 (hFH w hwP)
    filter_upwards [h1, h2] with z hz1 hz2
    by_cases hzw : z = w
    · subst hzw; simp [hwP]
    · have hzP : z ∉ P := fun h => hz1 (by simp [hzw, h])
      simp only [hzP, if_false]
      exact (hz2 hzw).symm
  · refine (hF w hw hwP).congr ?_
    filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds hwP] with z hz
    have hz' : z ∉ P := hz
    simp [hz']

/-- **Cauchy–Pompeiu at a point where `χ = 1`**: `∫ ∂̄χ · (z − a)⁻¹ = −π`. -/
theorem integral_localDbar_mul_inv_sub (χ : 𝓓(Ω₀, ℂ)) {a : ℂ} (ha : ∀ᶠ z in 𝓝 a, χ z = 1) :
    ∫ z, localDbar χ z * (z - a)⁻¹ = -(Real.pi : ℂ) := by
  have h := ArithCoh.Archimedean.complexFibreRR_cauchyPompeiu χ.hasCompactSupport
    (χ.contDiff.of_le (by norm_num)) a
  rw [ha.self_of_nhds, mul_one] at h
  rw [← h]
  congr 1
  funext z
  ring

/-- The local form of `h f′/f` at a zero of finite order. -/
theorem logDeriv_sub_eventuallyEq {f h : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hh : AnalyticAt ℂ h a) (hfin : analyticOrderAt f a ≠ ⊤) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H a ∧
      (fun z => h z * deriv f z / f z - (analyticOrderNatAt f a : ℂ) * h a * (z - a)⁻¹)
        =ᶠ[𝓝[≠] a] H := by
  set n := analyticOrderNatAt f a
  have hn : analyticOrderAt f a = n := (Nat.cast_analyticOrderNatAt hfin).symm
  obtain ⟨g, hg, hga, hfg⟩ := (hf.analyticOrderAt_eq_natCast).1 hn
  obtain ⟨p, hp⟩ := hh
  have hds : AnalyticAt ℂ (dslope h a) a := hp.has_fpower_series_dslope_fslope.analyticAt
  refine ⟨fun z => (n : ℂ) * dslope h a z + h z * deriv g z / g z,
    (analyticAt_const.mul hds).add ((hp.analyticAt.mul hg.deriv).div hg hga), ?_⟩
  -- on a neighbourhood: `f = (z − a)^n g`, `g ≠ 0`
  have hV : ∀ᶠ z in 𝓝 a, (∀ᶠ w in 𝓝 z, f w = (w - a) ^ n • g w) ∧ g z ≠ 0 ∧
      DifferentiableAt ℂ g z :=
    hfg.eventually_nhds.and ((hg.continuousAt.eventually_ne hga).and
      (hg.eventually_analyticAt.mono fun z hz => hz.differentiableAt))
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [hV] with z ⟨hz1', hz2, hz3⟩ hza
  have hz1 : f =ᶠ[𝓝 z] fun w => (w - a) ^ n • g w := hz1'
  have hza' : z - a ≠ 0 := sub_ne_zero.2 hza
  have hfz : f z = (z - a) ^ n * g z := hz1.self_of_nhds
  have hd : deriv f z = (n : ℂ) * (z - a) ^ (n - 1) * g z + (z - a) ^ n * deriv g z := by
    rw [hz1.deriv_eq]
    simp only [smul_eq_mul]
    have h1 : HasDerivAt (fun w => (w - a) ^ n) ((n : ℂ) * (z - a) ^ (n - 1)) z := by
      simpa using ((hasDerivAt_id z).sub_const a).pow n
    exact (h1.fun_mul hz3.hasDerivAt).deriv
  rw [hfz, hd, dslope_of_ne _ hza, slope_def_field]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · simp only [h0, Nat.cast_zero, pow_zero, one_mul, zero_mul, zero_add]
    field_simp
    ring
  · have hpow : (z - a) ^ n = (z - a) ^ (n - 1) * (z - a) := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    rw [hpow]
    field_simp
    ring

/-- **The argument principle with weight, cutoff form.** Let `χ` be a test function on `Ω₀`
with `χ = 1` near each point of the finite set `P`, `f, h` analytic on `Ω₀`, and suppose every zero
of `f` in `Ω₀` lies in `P` and has finite order. Then
`∫ ∂̄χ · h f′/f = −π Σ_{a ∈ P} ord_a(f) h(a)`. -/
theorem integral_localDbar_mul_logDeriv (χ : 𝓓(Ω₀, ℂ)) {P : Finset ℂ}
    (hPΩ : ∀ a ∈ P, a ∈ (Ω₀ : Set ℂ)) (hχ1 : ∀ a ∈ P, ∀ᶠ z in 𝓝 a, χ z = 1)
    {f h : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω₀) (hh : AnalyticOnNhd ℂ h Ω₀)
    (hzero : ∀ z ∈ (Ω₀ : Set ℂ), f z = 0 → z ∈ P) (hfin : ∀ a ∈ P, analyticOrderAt f a ≠ ⊤) :
    ∫ z, localDbar χ z * (h z * deriv f z / f z) =
      -(Real.pi : ℂ) * ∑ a ∈ P, (analyticOrderNatAt f a : ℂ) * h a := by
  set c : ℂ → ℂ := fun a => (analyticOrderNatAt f a : ℂ) * h a
  set D : ℂ → ℂ := fun z => h z * deriv f z / f z - ∑ b ∈ P, c b * (z - b)⁻¹
  -- `D` has removable singularities on `P`
  have hDan : ∀ w ∈ (Ω₀ : Set ℂ), w ∉ P → AnalyticAt ℂ D w := by
    intro w hw hwP
    have hfw : f w ≠ 0 := fun h0 => hwP (hzero w hw h0)
    refine (((hh w hw).mul (hf w hw).deriv).div (hf w hw) hfw).sub ?_
    refine Finset.analyticAt_fun_sum _ fun b hb => analyticAt_const.mul ?_
    exact (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 fun h => hwP (by simp only [id] at h; exact h ▸ hb))
  have hDP : ∀ a ∈ P, ∃ H : ℂ → ℂ, AnalyticAt ℂ H a ∧ D =ᶠ[𝓝[≠] a] H := by
    intro a ha
    obtain ⟨H, hH, hev⟩ := logDeriv_sub_eventuallyEq (hf a (hPΩ a ha)) (hh a (hPΩ a ha))
      (hfin a ha)
    refine ⟨fun z => H z - ∑ b ∈ P.erase a, c b * (z - b)⁻¹, hH.sub ?_, ?_⟩
    · refine Finset.analyticAt_fun_sum _ fun b hb => analyticAt_const.mul ?_
      exact (analyticAt_id.sub analyticAt_const).inv
        (sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hb) h.symm)
    · filter_upwards [hev] with z hz
      simp only [D, ← Finset.add_sum_erase P _ ha, ← hz]
      ring
  obtain ⟨G, hG, hGD⟩ := exists_analyticOnNhd_update P hDan hDP
  -- pointwise decomposition (both sides vanish where `∂̄χ = 0`, in particular on `P`)
  have hdχ : ∀ a ∈ P, localDbar χ a = 0 := fun a ha =>
    (ArithCoh.Archimedean.complexFibreRR_localDbar_eventually_zero χ (hχ1 a ha)).self_of_nhds
  have hpt : (fun z => localDbar χ z * (h z * deriv f z / f z)) =
      fun z => localDbar χ z * G z + ∑ b ∈ P, c b * (localDbar χ z * (z - b)⁻¹) := by
    funext z
    by_cases hz : z ∈ P
    · simp [hdχ z hz]
    · rw [hGD z hz]
      simp only [D, mul_sub, Finset.mul_sum]
      have hc : ∀ b, localDbar χ z * (c b * (z - b)⁻¹) = c b * (localDbar χ z * (z - b)⁻¹) :=
        fun b => by ring
      simp only [hc, sub_add_cancel]
  have hint_b : ∀ b ∈ P, Integrable fun z => c b * (localDbar χ z * (z - b)⁻¹) := by
    intro b _
    refine (Integrable.const_mul ?_ _)
    have := ArithCoh.Archimedean.complexFibreRR_cauchyPompeiu_integrable χ.hasCompactSupport
      (χ.contDiff.of_le (by norm_num)) b
    refine this.congr (Eventually.of_forall fun z => ?_)
    ring
  rw [hpt, integral_add (integrable_localDbar_mul χ hG.continuousOn)
    (integrable_finset_sum P hint_b), integral_finset_sum P hint_b,
    ArithCoh.Archimedean.integral_localDbar_test_mul_analytic_eq_zero χ G hG, zero_add,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [integral_const_mul, integral_localDbar_mul_inv_sub χ (hχ1 b hb)]
  ring

end ArithCoh.Theta
