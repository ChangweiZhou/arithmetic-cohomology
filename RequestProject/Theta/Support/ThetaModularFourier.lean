module

public import RequestProject.Theta.Analytic.PoissonMulti
public import RequestProject.Theta.Analytic.ThetaParseval
public import RequestProject.Theta.Analytic.ThetaMetricIntegral
public import RequestProject.Theta.Analytic.ThetaInversionReal
public import Mathlib.Analysis.Complex.Liouville

/-!
# Uniqueness of the Riemann theta function (marking independence of `‖θ‖`, layer F)

**`eq_mul_riemannTheta_of_functional_eq`**: an entire function `G` on `ℂ^ι` with the functional
equations of `θ(·, Ω)` on the generators,
`G(z + eₖ) = G(z)` and `G(z + Ωeₖ) = exp(-πi Ωₖₖ - 2πi zₖ) G(z)`,
is `G(0-th coefficient) · θ`.

Route (Fourier coefficients on horizontal tori):
* `int_vec_induction`: a function on `ℤ^ι` invariant under the unit steps is constant;
* `eq_zero_of_fourierCoeff_eq_zero`: a continuous `ℤ^ι`-periodic function with vanishing Fourier
  coefficients vanishes (Mathlib's multivariate Fourier series);
* `integral_cube_add_real`: translation invariance of the cube integral of a periodic function;
* **`integral_cube_shift_eq`**: for `H` entire and `ℤ^ι`-periodic, `w ↦ ∫_{(0,1]^ι} H(x + w) dx`
  is constant (holomorphic in `w`, by differentiation under the integral with Cauchy
  estimates, and constant along real directions, so constant by the identity theorem);
* the coefficients `aₙ = ∫ G(x + w) e^{-2πi n·(x + w)} dx` are independent of `w` and satisfy
  `aₙ = a₀ e^{πi nᵀΩn}`; they are `a₀` times those of `θ`.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Set UnitAddTorus Filter Topology Metric Matrix
open scoped Real ComplexConjugate

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Induction on `ℤ^ι` -/

theorem int_vec_induction {α : Sort*} (f : (ι → ℤ) → α)
    (h : ∀ n k, f (n + Pi.single k 1) = f n) (n : ι → ℤ) : f n = f 0 := by
  have step : ∀ (v : ι → ℤ) (k : ι) (j : ℤ), f (v + j • Pi.single k 1) = f v := by
    intro v k j
    induction j using Int.induction_on with
    | zero => simp
    | succ j ih =>
      rw [add_smul, one_smul, ← add_assoc, h, ih]
    | pred j ih =>
      have e1 : v + (-(j : ℤ) - 1) • (Pi.single k 1 : ι → ℤ) + Pi.single k 1 =
          v + (-(j : ℤ)) • (Pi.single k 1 : ι → ℤ) := by module
      rw [← h, e1, ih]
  have hs : ∀ s : Finset ι, f (∑ k ∈ s, n k • Pi.single k 1) = f 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, add_comm, step, ih]
  have hn : n = ∑ k, n k • Pi.single k 1 := by
    conv_lhs => rw [← Finset.univ_sum_single n]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hn]
  exact hs _

/-! ### Fourier uniqueness and translation invariance on the torus -/

/-- A continuous `ℤ^ι`-periodic function with vanishing Fourier coefficients vanishes. -/
theorem eq_zero_of_fourierCoeff_eq_zero {D : (ι → ℝ) → ℂ} (hD : Continuous D)
    (hper : ∀ x (n : ι → ℤ), D (intRVec n + x) = D x)
    (hc : ∀ k : ι → ℤ, ∫ x, D x * fourierChar (-k) x ∂(cubeMeasure ι) = 0) (x : ι → ℝ) :
    D x = 0 := by
  set F := torusLift D hD hper
  have hcoef : ∀ k, mFourierCoeff F k = 0 := fun k => by
    change ∫ t, mFourier (-k) t • F t ∂(Measure.pi fun _ : ι => AddCircle.haarAddCircle (T := 1))
      = _
    rw [integral_torus_eq_cube _ ((mFourier (-k)).continuous.smul F.continuous)]
    simp_rw [smul_eq_mul, mFourier_torusProj, F, torusLift_proj, mul_comm (fourierChar _ _)]
    exact hc k
  have hs : Summable (mFourierCoeff F) := by
    rw [show (mFourierCoeff F : (ι → ℤ) → ℂ) = fun _ => 0 from funext hcoef]
    exact summable_zero
  have h := hasSum_mFourier_series_apply_of_summable hs (torusProj x)
  simp only [hcoef, zero_smul] at h
  rw [← torusLift_proj D hD hper x]
  exact h.unique hasSum_zero

theorem torusProj_add (x y : ι → ℝ) : torusProj (x + y) = torusProj x + torusProj y := by
  funext i
  simp only [torusProj, Pi.add_apply]
  rfl

/-- Translation invariance of the cube integral of a continuous periodic function. -/
theorem integral_cube_add_real {P : (ι → ℝ) → ℂ} (hP : Continuous P)
    (hper : ∀ x (n : ι → ℤ), P (intRVec n + x) = P x) (r : ι → ℝ) :
    ∫ x, P (x + r) ∂(cubeMeasure ι) = ∫ x, P x ∂(cubeMeasure ι) := by
  set F := torusLift P hP hper
  have h1 : ∀ x, P (x + r) = F (torusProj x + torusProj r) := fun x => by
    rw [← torusProj_add, torusLift_proj]
  have h2 : ∀ x, P x = F (torusProj x) := fun x => by rw [torusLift_proj]
  simp_rw [h1]
  conv_rhs => simp only [h2]
  rw [← integral_torus_eq_cube (fun t => F (t + torusProj r))
      (F.continuous.comp (continuous_id.add continuous_const)),
    ← integral_torus_eq_cube F F.continuous]
  exact integral_add_right_eq_self (fun t => F t) (torusProj r)

/-! ### Cube integrals of entire periodic functions do not depend on the horizontal torus -/

theorem frequently_real_axis {P : ℂ → Prop} (hP : ∀ s : ℝ, P s) :
    ∃ᶠ t in 𝓝[≠] (0 : ℂ), P t := by
  set u : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hu0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h2
  have hu : Tendsto u atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 0).comp hu0
      simpa [u, Function.comp_def] using this
    · simp only [u, mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
      have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      exact (div_pos one_pos this).ne'
  exact hu.frequently (Eventually.frequently (Eventually.of_forall fun n => hP _))

theorem hasDerivAt_integral_cube_line {H : (ι → ℂ) → ℂ} (hH : Differentiable ℂ H)
    (w V : ι → ℂ) (t₀ : ℂ) :
    HasDerivAt (fun t : ℂ => ∫ x, H (realVec x + (w + t • V)) ∂(cubeMeasure ι))
      (∫ x, fderiv ℂ H (realVec x + (w + t₀ • V)) V ∂(cubeMeasure ι)) t₀ := by
  haveI := isProbabilityMeasure_cubeMeasure (ι := ι)
  have hrv : Continuous (realVec : (ι → ℝ) → ι → ℂ) := continuous_realVec
  have hcont : Continuous fun p : (ι → ℝ) × ℂ => H (realVec p.1 + (w + p.2 • V)) :=
    hH.continuous.comp ((hrv.comp continuous_fst).add
      (continuous_const.add (continuous_snd.smul continuous_const)))
  set K := (univ.pi fun _ : ι => Icc (0 : ℝ) 1) ×ˢ closedBall t₀ 2
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have hderiv : ∀ x t, HasDerivAt (fun t : ℂ => H (realVec x + (w + t • V)))
      (fderiv ℂ H (realVec x + (w + t • V)) V) t := by
    intro x t
    have h1 : HasDerivAt (fun t : ℂ => realVec x + (w + t • V)) V t := by
      simpa using (((hasDerivAt_id t).smul_const V).const_add w).const_add (realVec x)
    exact (hH _).hasFDerivAt.comp_hasDerivAt t h1
  have hcube : ∀ᵐ x ∂(cubeMeasure ι), x ∈ univ.pi fun _ : ι => Icc (0 : ℝ) 1 := by
    rw [cubeMeasure_eq_restrict]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)]
      with x hx
    exact pi_mono (fun _ _ => Ioc_subset_Icc_self) hx
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (ball_mem_nhds t₀ one_pos) (Eventually.of_forall fun t => ?_) ?_ ?_ ?_
    (integrable_const C) (ae_of_all _ fun x t _ => hderiv x t)).2
  · exact (hcont.comp (Continuous.prodMk_left t)).aestronglyMeasurable
  · exact integrable_cube_of_continuous (hcont.comp (Continuous.prodMk_left t₀))
  · exact ((measurable_fderiv_apply_const ℂ H V).comp
      (hrv.add continuous_const).measurable).aestronglyMeasurable
  · filter_upwards [hcube] with x hx t ht
    rw [← (hderiv x t).deriv]
    have hd : DiffContOnCl ℂ (fun τ : ℂ => H (realVec x + (w + τ • V))) (ball t 1) :=
      (Differentiable.diffContOnCl fun τ => (hderiv x τ).differentiableAt)
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hd (C := C)
      fun z hz => hC (x, z) ⟨hx, by
        rw [mem_closedBall]
        rw [mem_sphere] at hz
        rw [mem_ball] at ht
        calc dist z t₀ ≤ dist z t + dist t t₀ := dist_triangle _ _ _
          _ ≤ 2 := by linarith⟩
    simpa using this

/-- **The cube integral of an entire `ℤ^ι`-periodic function does not depend on the horizontal
torus**: `∫_{(0,1]^ι} H(x + w) dx = ∫_{(0,1]^ι} H(x) dx`. -/
theorem integral_cube_shift_eq {H : (ι → ℂ) → ℂ} (hH : Differentiable ℂ H)
    (hper : ∀ z (n : ι → ℤ), H (z + intVec n) = H z) (w : ι → ℂ) :
    ∫ x, H (realVec x + w) ∂(cubeMeasure ι) = ∫ x, H (realVec x) ∂(cubeMeasure ι) := by
  set J : (ι → ℂ) → ℂ := fun w => ∫ x, H (realVec x + w) ∂(cubeMeasure ι)
  have hreal : ∀ w (r : ι → ℝ), J (w + realVec r) = J w := by
    intro w r
    have hP : Continuous fun x : ι → ℝ => H (realVec x + w) :=
      hH.continuous.comp (continuous_realVec.add continuous_const)
    have := integral_cube_add_real hP (fun x n => by
      rw [realVec_add', show realVec (intRVec n) = intVec n from (intVec_eq_realVec n).symm]
      rw [show intVec n + realVec x + w = realVec x + w + intVec n by abel, hper]) r
    simp only [J]
    rw [← this]
    congr 1
    funext x
    rw [realVec_add']
    congr 1
    abel
  have hline : ∀ w (v : ι → ℝ) (t : ℂ), J (w + t • realVec v) = J w := by
    intro w v t
    have hd : Differentiable ℂ fun t : ℂ => J (w + t • realVec v) := fun t =>
      (hasDerivAt_integral_cube_line hH w (realVec v) t).differentiableAt
    have han : AnalyticOnNhd ℂ (fun t : ℂ => J (w + t • realVec v)) univ :=
      analyticOnNhd_univ_iff_differentiable.2 hd
    have := han.eqOn_of_preconnected_of_frequently_eq (g := fun _ => J w) analyticOnNhd_const
      isPreconnected_univ (mem_univ 0) (frequently_real_axis fun s => by
        have : (s : ℂ) • realVec v = realVec (s • v) := by
          funext i; simp [realVec]
        simp only [this, hreal]) (mem_univ t)
    exact this
  have hw : w = ((0 : ι → ℂ) + I • realVec (fun i => (w i).im)) + realVec (fun i => (w i).re) := by
    funext i
    simp only [Pi.add_apply, realVec, Pi.smul_apply, smul_eq_mul, zero_add]
    rw [mul_comm, add_comm]
    exact (re_add_im _).symm
  have h0 : J 0 = ∫ x, H (realVec x) ∂(cubeMeasure ι) := by simp [J]
  rw [← h0]
  change J w = J 0
  rw [hw, hreal, hline]

/-! ### Uniqueness of `θ` -/

/-- The character `z ↦ exp(-2πi nᵀz)`. -/
def thetaChi (n : ι → ℤ) (z : ι → ℂ) : ℂ := cexp (-2 * π * I * thetaPair (intVec n) z)

theorem thetaChi_add (n : ι → ℤ) (z u : ι → ℂ) :
    thetaChi n (z + u) = thetaChi n z * thetaChi n u := by
  rw [thetaChi, thetaChi, thetaChi, ← Complex.exp_add, thetaPair_add_right]
  ring_nf

theorem thetaChi_intVec (n m : ι → ℤ) : thetaChi n (intVec m) = 1 := by
  rw [thetaChi, thetaPair_intVec]
  have : -2 * π * I * ((∑ i, n i * m i : ℤ) : ℂ) = ((-(∑ i, n i * m i) : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem thetaChi_add_left (n m : ι → ℤ) (z : ι → ℂ) :
    thetaChi (n + m) z = thetaChi n z * thetaChi m z := by
  rw [thetaChi, thetaChi, thetaChi, ← Complex.exp_add, intVec_add, thetaPair_add_left]
  ring_nf

theorem differentiable_thetaChi (n : ι → ℤ) : Differentiable ℂ (thetaChi n) := by
  unfold thetaChi thetaPair
  fun_prop

theorem thetaChi_realVec (k : ι → ℤ) (x : ι → ℝ) : thetaChi k (realVec x) = fourierChar (-k) x := by
  rw [thetaChi, fourierChar]
  congr 1
  simp only [thetaPair, intVec, realVec, Pi.neg_apply, Int.cast_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The Fourier coefficients of `θ` on a horizontal torus. -/
theorem integral_riemannTheta_mul_fourierChar {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef)
    (w : ι → ℂ) (k : ι → ℤ) :
    ∫ x, riemannTheta Ω (realVec x + w) * fourierChar (-k) x ∂(cubeMeasure ι) =
      thetaTerm Ω w k := by
  haveI := isProbabilityMeasure_cubeMeasure (ι := ι)
  simp_rw [riemannTheta_realVec_add Ω w]
  rw [integral_tsum_fourier_mul (thetaTerm Ω w) (summable_norm_thetaTerm hΩ w)
    (continuous_fourierChar (-k)) (C := 1) (fun x => (norm_fourierChar _ x).le)]
  simp_rw [fourierChar_mul, integral_fourierChar]
  rw [tsum_eq_single k fun n hn => by
    rw [if_neg (fun h => hn (by simpa [add_neg_eq_zero] using h)), mul_zero]]
  simp

/-- **Uniqueness of `θ`**: an entire function with the functional equations of `θ(·, Ω)` on the
generators of the period lattice is a constant multiple of `θ(·, Ω)`. -/
theorem eq_mul_riemannTheta_of_functional_eq {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω)
    {G : (ι → ℂ) → ℂ} (hG : Differentiable ℂ G)
    (h1 : ∀ k z, G (z + intVec (Pi.single k 1)) = G z)
    (h2 : ∀ k z, G (z + Ω *ᵥ intVec (Pi.single k 1)) =
      cexp (-π * I * thetaQuad Ω (intVec (Pi.single k 1)) -
        2 * π * I * thetaPair (intVec (Pi.single k 1)) z) * G z) (z : ι → ℂ) :
    G z = (∫ x, G (realVec x) ∂(cubeMeasure ι)) * riemannTheta Ω z := by
  haveI := isProbabilityMeasure_cubeMeasure (ι := ι)
  -- periodicity under `ℤ^ι`
  have hper : ∀ z (n : ι → ℤ), G (z + intVec n) = G z := by
    intro z n
    refine int_vec_induction (fun n => G (z + intVec n)) (fun n k => ?_) n |>.trans ?_
    · simp only [intVec_add, ← add_assoc, h1]
    · simp [intVec_zero]
  set H : (ι → ℤ) → (ι → ℂ) → ℂ := fun n z => G z * thetaChi n z
  have hHd : ∀ n, Differentiable ℂ (H n) := fun n => hG.mul (differentiable_thetaChi n)
  have hHper : ∀ n z (m : ι → ℤ), H n (z + intVec m) = H n z := by
    intro n z m
    simp only [H, hper, thetaChi_add, thetaChi_intVec, mul_one]
  set a : (ι → ℤ) → ℂ := fun n => ∫ x, H n (realVec x) ∂(cubeMeasure ι)
  have ha : ∀ n w, ∫ x, H n (realVec x + w) ∂(cubeMeasure ι) = a n := fun n w =>
    integral_cube_shift_eq (hHd n) (hHper n) w
  -- the recursion `aₙ = Eₙ a_{n+eₖ}`
  have hrec : ∀ n k, a n = cexp (-π * I * thetaQuad Ω (intVec (Pi.single k 1)) -
      2 * π * I * thetaPair (intVec n) (Ω *ᵥ intVec (Pi.single k 1))) *
        a (n + Pi.single k 1) := by
    intro n k
    rw [← ha n (Ω *ᵥ intVec (Pi.single k 1)), ← integral_const_mul]
    congr 1
    funext x
    simp only [H]
    rw [h2, thetaChi_add, thetaChi_add_left]
    set A := thetaQuad Ω (intVec (Pi.single k 1))
    set B := thetaPair (intVec (Pi.single k 1)) (realVec x)
    set C := thetaPair (intVec n) (Ω *ᵥ intVec (Pi.single k 1))
    have hC : thetaChi n (Ω *ᵥ intVec (Pi.single k 1)) = cexp (-2 * π * I * C) := rfl
    have hB : thetaChi (Pi.single k 1) (realVec x) = cexp (-2 * π * I * B) := rfl
    rw [hC, hB]
    have e1 : cexp (-π * I * A - 2 * π * I * B) * cexp (-2 * π * I * C) =
        cexp (-π * I * A - 2 * π * I * C) * cexp (-2 * π * I * B) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf
    calc cexp (-π * I * A - 2 * π * I * B) * G (realVec x) *
          (thetaChi n (realVec x) * cexp (-2 * π * I * C))
        = (cexp (-π * I * A - 2 * π * I * B) * cexp (-2 * π * I * C)) *
          (G (realVec x) * thetaChi n (realVec x)) := by ring
      _ = _ := by rw [e1]; ring
  -- `bₙ = aₙ e^{-πi nᵀΩn}` is constant
  have hb : ∀ n, a n * cexp (-π * I * thetaQuad Ω (intVec n)) = a 0 := by
    intro n
    have := int_vec_induction (fun n => a n * cexp (-π * I * thetaQuad Ω (intVec n)))
      (fun n k => ?_) n
    · simpa [intVec_zero, thetaQuad] using this
    · simp only
      rw [hrec n k, intVec_add, thetaQuad_add hΩ.1]
      set u := intVec (Pi.single k 1)
      rw [show thetaPair (intVec n) (Ω *ᵥ u) = thetaPair (intVec n) (Ω *ᵥ u) from rfl]
      have : cexp (-π * I * (thetaQuad Ω (intVec n) + 2 * thetaPair (intVec n) (Ω *ᵥ u) +
          thetaQuad Ω u)) = cexp (-π * I * thetaQuad Ω u - 2 * π * I *
            thetaPair (intVec n) (Ω *ᵥ u)) * cexp (-π * I * thetaQuad Ω (intVec n)) := by
        rw [← Complex.exp_add]; ring_nf
      rw [this]
      ring
  -- Fourier coefficients
  set a0 := a 0
  have hG0 : a0 = ∫ x, G (realVec x) ∂(cubeMeasure ι) := by
    simp only [a0, a, H]
    congr 1
    funext x
    rw [show thetaChi 0 (realVec x) = 1 by simp [thetaChi, intVec_zero, thetaPair]]
    ring
  rw [← hG0]
  have hD : Continuous fun x : ι → ℝ => G (realVec x + z) - a0 * riemannTheta Ω (realVec x + z) :=
    (hG.continuous.comp (continuous_realVec.add continuous_const)).sub
      (continuous_const.mul ((riemannTheta_continuous hΩ.2).comp
        (continuous_realVec.add continuous_const)))
  have hDper : ∀ x (n : ι → ℤ), G (realVec (intRVec n + x) + z) -
      a0 * riemannTheta Ω (realVec (intRVec n + x) + z) =
        G (realVec x + z) - a0 * riemannTheta Ω (realVec x + z) := by
    intro x n
    have e : realVec (intRVec n + x) + z = realVec x + z + intVec n := by
      rw [realVec_add', ← intVec_eq_realVec]; abel
    rw [e, hper, riemannTheta_add_int]
  have hcoef : ∀ k : ι → ℤ, ∫ x, (G (realVec x + z) - a0 * riemannTheta Ω (realVec x + z)) *
      fourierChar (-k) x ∂(cubeMeasure ι) = 0 := by
    intro k
    have hGi : Integrable (fun x => G (realVec x + z) * fourierChar (-k) x) (cubeMeasure ι) :=
      integrable_cube_of_continuous ((hG.continuous.comp
        (continuous_realVec.add continuous_const)).mul (continuous_fourierChar _))
    have hθi : Integrable (fun x => a0 * riemannTheta Ω (realVec x + z) * fourierChar (-k) x)
        (cubeMeasure ι) :=
      integrable_cube_of_continuous ((continuous_const.mul ((riemannTheta_continuous hΩ.2).comp
        (continuous_realVec.add continuous_const))).mul (continuous_fourierChar _))
    simp_rw [sub_mul]
    rw [integral_sub hGi hθi]
    simp_rw [mul_assoc a0]
    rw [integral_const_mul, integral_riemannTheta_mul_fourierChar hΩ.2]
    have hGk : ∀ x, G (realVec x + z) * fourierChar (-k) x =
        H k (realVec x + z) * cexp (2 * π * I * thetaPair (intVec k) z) := by
      intro x
      simp only [H]
      rw [thetaChi_add, ← thetaChi_realVec]
      have e : thetaChi k z * cexp (2 * π * I * thetaPair (intVec k) z) = 1 := by
        rw [thetaChi, ← Complex.exp_add]; ring_nf; simp
      calc G (realVec x + z) * thetaChi k (realVec x)
          = G (realVec x + z) * thetaChi k (realVec x) *
            (thetaChi k z * cexp (2 * π * I * thetaPair (intVec k) z)) := by rw [e, mul_one]
        _ = _ := by ring
    simp_rw [hGk]
    rw [integral_mul_const, ha]
    have := hb k
    rw [thetaTerm_eq]
    have hak : a k = a0 * cexp (π * I * thetaQuad Ω (intVec k)) := by
      rw [← this, mul_assoc, ← Complex.exp_add]
      ring_nf
      simp
    rw [hak, mul_assoc, ← Complex.exp_add]
    ring_nf
  have := eq_zero_of_fourierCoeff_eq_zero hD hDper hcoef 0
  rw [show realVec (0 : ι → ℝ) + z = z by funext i; simp [realVec]] at this
  exact sub_eq_zero.1 this

end ArithCoh.Theta
