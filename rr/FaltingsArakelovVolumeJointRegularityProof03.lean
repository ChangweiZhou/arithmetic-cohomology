import FaltingsArakelovVolumeJointRegularityProof02

/-! # MJR (2), part 3: joint regularity of the Green function

For `q` near `q₀`, `u_q = ψ_{φ₀ q} + D_q` with `D_q` the smooth regular part of part 2. The
uniform `C⁰` estimate (`arakelovScalarC0Estimate_of_connected`), applied to
`D_q - D_{q₁} - (mean)`, whose Faltings Laplacian is `r_{q₁} - r_q`, gives
`sup |D_q - D_{q₁}| → 0` as `q → q₁` (`arakelovJRRegular_uniform`): the residuals are jointly
continuous in `(q, p)` on a compact space, and the means `-∫ ψ_b dμ` are a convolution of a
compactly supported continuous function with `log |·|`. Hence `(q, p) ↦ D_q(p)` is jointly
continuous (`arakelovJRRegular_continuousAt`), and with the explicit parametrix this gives

* `arakelovGreenJointRegularity : ArakelovGreenJointRegularity C σ hSmooth P A hConnected`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set Metric
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology ContDiff Distributions Convolution
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- A function on `X × Y`, `Y` compact, continuous at every `(x₀, y)`, is uniformly close to its
slice at `x₀` for `x` near `x₀`. -/
theorem arakelovJR_uniform_of_continuousAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (F : X × Y → ℂ) (x₀ : X)
    (hF : ∀ y, ContinuousAt F (x₀, y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∀ y, ‖F (x, y) - F (x₀, y)‖ < ε := by
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x₀)
    (P := fun x y => ‖F (x, y) - F (x₀, y)‖ < ε) (fun y _ => by
      have h1 : ContinuousAt (fun z : X × Y => F z - F (x₀, z.2)) (x₀, y) :=
        (hF y).sub (ContinuousAt.comp (x := (x₀, y)) (f := fun z : X × Y => (x₀, z.2)) (hF y)
          (continuousAt_const.prodMk continuousAt_snd))
      have h0 : ‖F (x₀, y) - F (x₀, y)‖ < ε := by simpa using hε
      exact h1.norm.eventually (gt_mem_nhds h0))
  filter_upwards [h] with x hx y using hx y (mem_univ y)

section Surface
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovJR3PointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovJR3PointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovJR3PointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
local instance arakelovJR3PointT2 :
    T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ
local instance arakelovJR3PointCompact :
    CompactSpace (ComplexRationalPoint C σ) := complexRationalPoint_compactSpace C σ

local notation "Pt" => ComplexRationalPoint C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "ι[" q "]" => complexFibreCanonicalUnitFrameChart C σ q
local notation "φ[" q "]" => complexFibreLineFrameChart C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitFrameChart C σ q)
local notation "ρ[" q "]" => arakelovJRRadius C σ hSmooth q
local notation "a[" q "]" => (complexFibreLineFrameChart C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitFrameChart C σ q)) q
local notation "χ[" q "]" => arakelovJRCutoff C σ hSmooth q
local notation "Sm" => complexFibreSmoothScalarSubmodule C σ hSmooth

/-- The frozen neighbourhood of `q₀`. -/
def arakelovJRNbhd (q₀ : Pt) : Set Pt :=
  (φ[q₀]).source ∩ (φ[q₀]) ⁻¹' ball a[q₀] (ρ[q₀])

theorem arakelovJRNbhd_isOpen (q₀ : Pt) : IsOpen (arakelovJRNbhd C σ hSmooth q₀) :=
  (φ[q₀]).continuousOn.isOpen_inter_preimage (φ[q₀]).open_source isOpen_ball

theorem arakelovJRNbhd_self (q₀ : Pt) : q₀ ∈ arakelovJRNbhd C σ hSmooth q₀ :=
  ⟨arakelovJR_mem_source C σ hSmooth q₀, mem_ball_self (arakelovJRRadius_pos C σ hSmooth q₀)⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "μA" => complexFibreGlobalAreaMeasure C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) P A
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A

/-- Points are `μ_A`-null. -/
theorem arakelovJR_measure_singleton (q : Pt) : μA {q} = 0 := by
  rw [complexFibreGlobalAreaMeasure, Measure.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.map_apply_of_aemeasurable
    (complexFibreChartAreaInverse_aemeasurable C σ hSmooth O P A i) (measurableSet_singleton q)]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply'
    (complexFibreLineFrameChart C σ hSmooth O i.val).open_target.measurableSet]
  refine measure_mono_null (fun z hz => ?_)
    (measure_singleton ((complexFibreLineFrameChart C σ hSmooth O i.val) q))
  have h1 : (complexFibreLineFrameChart C σ hSmooth O i.val).symm z = q := hz.1
  have h2 := (complexFibreLineFrameChart C σ hSmooth O i.val).right_inv hz.2
  rw [h1] at h2
  exact h2.symm

/-! ### The mean of the frozen parametrix -/

/-- The compactly supported continuous mass `A χ₀`. -/
def arakelovJRMass (q₀ : Pt) (z : ℂ) : ℂ := (A.weight ι[q₀] z : ℂ) * χ[q₀] z

theorem arakelovJRMass_continuous (q₀ : Pt) : Continuous (arakelovJRMass C σ hSmooth A q₀) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hz : z ∈ (φ[q₀]).target
  · exact (Complex.continuous_ofReal.continuousAt.comp
      ((A.smooth ι[q₀]).continuousOn.continuousAt ((φ[q₀]).open_target.mem_nhds hz))).mul
      (χ[q₀]).contDiff.continuous.continuousAt
  · have hzt : z ∉ tsupport (χ[q₀] : ℂ → ℂ) := fun h => hz ((χ[q₀]).tsupport_subset h)
    have h0 : (χ[q₀] : ℂ → ℂ) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hzt
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [h0] with w hw
    simp only [arakelovJRMass, hw, Pi.zero_apply, mul_zero]

theorem arakelovJRMass_hasCompactSupport (q₀ : Pt) :
    HasCompactSupport (arakelovJRMass C σ hSmooth A q₀) :=
  (χ[q₀]).hasCompactSupport.mul_left

/-- `∫ ψ_b dμ_A = -(A χ₀ ⋆ log|·|)(b)`. -/
theorem arakelovJRPotential_integral (q₀ : Pt) (b : ℂ) :
    (∫ p, arakelovJRPotential C σ hSmooth q₀ b p ∂μA) =
      -((arakelovJRMass C σ hSmooth A q₀ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] chartLogNorm) b) := by
  have hgm : Measurable (arakelovJRChartPotential C σ hSmooth q₀ b) :=
    ((χ[q₀]).contDiff.continuous.measurable.mul
      (chartLogNorm_measurable.comp (measurable_id.sub measurable_const))).neg
  have hgi : Integrable (arakelovJRChartPotential C σ hSmooth q₀ b) :=
    ((chartLogNormAt_locallyIntegrable b).integrable_smul_left_of_hasCompactSupport
      (χ[q₀]).contDiff.continuous (χ[q₀]).hasCompactSupport).neg
  have hgz : ∀ z, z ∉ tsupport (χ[q₀] : ℂ → ℂ) → arakelovJRChartPotential C σ hSmooth q₀ b z = 0 :=
    fun z hz => by
      rw [arakelovJRChartPotential, image_eq_zero_of_notMem_tsupport hz, zero_mul, neg_zero]
  rw [arakelovJRPotential, complexFibreBorelChartExtension_integral C σ hSmooth O P A _ _ hgm hgi
    _ (χ[q₀]).hasCompactSupport (χ[q₀]).tsupport_subset hgz, convolution_def, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [arakelovJRChartPotential, arakelovJRMass, ContinuousLinearMap.mul_apply',
    chartLogNormAt, chartLogNorm, norm_sub_rev z b]
  ring

theorem arakelovJRPotential_integral_continuous (q₀ : Pt) :
    Continuous fun b => ∫ p, arakelovJRPotential C σ hSmooth q₀ b p ∂μA := by
  simp_rw [arakelovJRPotential_integral C σ hSmooth P A q₀]
  exact ((arakelovJRMass_hasCompactSupport C σ hSmooth A q₀).continuous_convolution_left
    (ContinuousLinearMap.mul ℂ ℂ) (arakelovJRMass_continuous C σ hSmooth A q₀)
    chartLogNorm_locallyIntegrable).neg

/-! ### The regular parts and their uniform continuity in the pole -/

variable (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "u[" q "]" => complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q

/-- The chosen regular part `D_q` for `q` in the frozen neighbourhood (`0` elsewhere). -/
def arakelovJRRegular (q₀ q : Pt) : Sm :=
  if h : q ∈ arakelovJRNbhd C σ hSmooth q₀ then
    Classical.choose (arakelovJR_exists_regular C σ hSmooth A P hConnected q₀ q h.1 h.2)
  else 0

theorem arakelovJRRegular_spec (q₀ q : Pt) (h : q ∈ arakelovJRNbhd C σ hSmooth q₀) (p : Pt)
    (hpq : p ≠ q) :
    (arakelovJRRegular C σ hSmooth P A hConnected q₀ q).val p =
      u[q] p - arakelovJRPotential C σ hSmooth q₀ ((φ[q₀]) q) p := by
  rw [arakelovJRRegular, dif_pos h]
  exact Classical.choose_spec
    (arakelovJR_exists_regular C σ hSmooth A P hConnected q₀ q h.1 h.2) p hpq

theorem arakelovJRRegular_integral (q₀ q : Pt) (h : q ∈ arakelovJRNbhd C σ hSmooth q₀) :
    (∫ p, (arakelovJRRegular C σ hSmooth P A hConnected q₀ q).val p ∂μA) =
      -∫ p, arakelovJRPotential C σ hSmooth q₀ ((φ[q₀]) q) p ∂μA := by
  have hae : (arakelovJRRegular C σ hSmooth P A hConnected q₀ q).val =ᵐ[μA]
      fun p => u[q] p - arakelovJRPotential C σ hSmooth q₀ ((φ[q₀]) q) p := by
    refine measure_mono_null (fun p hp => ?_) (arakelovJR_measure_singleton C σ hSmooth P A q)
    by_contra hpq
    exact hp (arakelovJRRegular_spec C σ hSmooth P A hConnected q₀ q h p hpq)
  have hψi : Integrable (arakelovJRPotential C σ hSmooth q₀ ((φ[q₀]) q)) μA := by
    have hgm : Measurable (arakelovJRChartPotential C σ hSmooth q₀ ((φ[q₀]) q)) :=
      ((χ[q₀]).contDiff.continuous.measurable.mul
        (chartLogNorm_measurable.comp (measurable_id.sub measurable_const))).neg
    have hgi : Integrable (arakelovJRChartPotential C σ hSmooth q₀ ((φ[q₀]) q)) :=
      ((chartLogNormAt_locallyIntegrable _).integrable_smul_left_of_hasCompactSupport
        (χ[q₀]).contDiff.continuous (χ[q₀]).hasCompactSupport).neg
    exact complexFibreBorelChartExtension_integrable C σ hSmooth O P A _ _ hgm hgi
      _ (χ[q₀]).hasCompactSupport (χ[q₀]).tsupport_subset fun z hz => by
        rw [arakelovJRChartPotential, image_eq_zero_of_notMem_tsupport hz, zero_mul, neg_zero]
  rw [integral_congr_ae hae, integral_sub
    (complexFibreNormalizedLogPotential_integrable C σ hSmooth P A hConnected q) hψi,
    complexFibreNormalizedLogPotential_integral, zero_sub]

/-- **Uniform continuity of the regular part in the pole.** -/
theorem arakelovJRRegular_uniform (q₀ q₁ : Pt) (h₁ : q₁ ∈ arakelovJRNbhd C σ hSmooth q₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 q₁, ∀ p, ‖(arakelovJRRegular C σ hSmooth P A hConnected q₀ q).val p -
      (arakelovJRRegular C σ hSmooth P A hConnected q₀ q₁).val p‖ < ε := by
  haveI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  obtain ⟨c, hc⟩ := arakelovScalarC0Estimate_of_connected C σ hSmooth P A hConnected
  set V : ℝ := Measure.real μA univ with hV
  have hV0 : 0 < V :=
    (complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth O P A q₁).lt_of_le' measureReal_nonneg
  set c' : ℝ := |c| + 1 with hc'
  have hc'0 : 0 < c' := by positivity
  -- residual closeness
  have hres := arakelovJR_uniform_of_continuousAt
    (fun x : Pt × Pt => arakelovJRResidual C σ hSmooth A q₀ ((φ[q₀]) x.1) x.2) q₁
    (fun p => arakelovJRResidual_continuousAt C σ hSmooth A q₀ h₁.1 h₁.2)
    (ε := ε / (2 * c')) (by positivity)
  -- mean closeness
  have hm : ContinuousAt (fun q => ∫ p, arakelovJRPotential C σ hSmooth q₀ ((φ[q₀]) q) p ∂μA) q₁ :=
    (arakelovJRPotential_integral_continuous C σ hSmooth P A q₀).continuousAt.comp
      ((φ[q₀]).continuousAt h₁.1)
  have hmean : ∀ᶠ q in 𝓝 q₁, ‖(∫ p, arakelovJRPotential C σ hSmooth q₀ ((φ[q₀]) q) p ∂μA) -
      ∫ p, arakelovJRPotential C σ hSmooth q₀ ((φ[q₀]) q₁) p ∂μA‖ < V * (ε / 2) := by
    have := (hm.sub (continuousAt_const (y := ∫ p, arakelovJRPotential C σ hSmooth q₀
      ((φ[q₀]) q₁) p ∂μA))).norm.eventually (gt_mem_nhds (show ‖(∫ p, arakelovJRPotential C σ
        hSmooth q₀ ((φ[q₀]) q₁) p ∂μA) - ∫ p, arakelovJRPotential C σ hSmooth q₀ ((φ[q₀]) q₁) p
          ∂μA‖ < V * (ε / 2) by rw [sub_self, norm_zero]; positivity))
    exact this
  filter_upwards [hres, hmean, (arakelovJRNbhd_isOpen C σ hSmooth q₀).mem_nhds h₁]
    with q hqr hqm hq p
  set D := arakelovJRRegular C σ hSmooth P A hConnected q₀ q
  set D₁ := arakelovJRRegular C σ hSmooth P A hConnected q₀ q₁
  set k : ℂ := ((V⁻¹ : ℝ) : ℂ) * ((∫ x, D.val x ∂μA) - ∫ x, D₁.val x ∂μA) with hk
  set t : Sm := D - D₁ - complexFibreSmoothScalarConstant C σ hSmooth k with ht
  have htv : ∀ x, t.val x = D.val x - D₁.val x - k := fun x => rfl
  have hDi : Integrable D.val μA := complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
    (complexFibreSmoothScalar_continuous C σ hSmooth D)
  have hD₁i : Integrable D₁.val μA := complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
    (complexFibreSmoothScalar_continuous C σ hSmooth D₁)
  have hmean0 : (∫ x, t.val x ∂μA) = 0 := by
    simp_rw [htv]
    rw [integral_sub (hDi.sub hD₁i) (integrable_const k), integral_sub hDi hD₁i, integral_const,
      Complex.real_smul, hk]
    change _ - (V : ℂ) * _ = _
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hV0.ne', Complex.ofReal_one, one_mul,
      sub_self]
  have hLt : ∀ x, (LF t).val x = arakelovJRResidual C σ hSmooth A q₀ ((φ[q₀]) q₁) x -
      arakelovJRResidual C σ hSmooth A q₀ ((φ[q₀]) q) x := by
    intro x
    rw [ht, complexFibreSmoothScalarFaltingsLaplacian_sub_constant, map_sub, Submodule.coe_sub,
      Pi.sub_apply,
      arakelovJR_regular_laplacian C σ hSmooth A P hConnected q₀ q hq.1 hq.2 D
        (arakelovJRRegular_spec C σ hSmooth P A hConnected q₀ q hq) x,
      arakelovJR_regular_laplacian C σ hSmooth A P hConnected q₀ q₁ h₁.1 h₁.2 D₁
        (arakelovJRRegular_spec C σ hSmooth P A hConnected q₀ q₁ h₁) x]
    ring
  have hB : ∀ x, ‖(LF t).val x‖ ≤ ε / (2 * c') := by
    intro x
    rw [hLt, norm_sub_rev]
    exact (hqr x).le
  have htp := hc t (ε / (2 * c')) hmean0 hB p
  have hcB : c * (ε / (2 * c')) ≤ ε / 2 := by
    have h1 : c * (ε / (2 * c')) ≤ |c| * (ε / (2 * c')) :=
      mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
    have h2 : |c| * (ε / (2 * c')) ≤ c' * (ε / (2 * c')) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : c' * (ε / (2 * c')) = ε / 2 := by field_simp
    linarith
  have hkb : ‖k‖ < ε / 2 := by
    rw [hk, arakelovJRRegular_integral C σ hSmooth P A hConnected q₀ q hq,
      arakelovJRRegular_integral C σ hSmooth P A hConnected q₀ q₁ h₁, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hV0.le), neg_sub_neg, norm_sub_rev]
    rw [inv_mul_lt_iff₀ hV0]
    exact hqm
  calc ‖D.val p - D₁.val p‖ = ‖t.val p + k‖ := by rw [htv]; ring_nf
    _ ≤ ‖t.val p‖ + ‖k‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (htp.trans hcB) hkb
    _ = ε := by ring

/-- **Joint continuity of the regular part** on the frozen neighbourhood times `X_σ`. -/
theorem arakelovJRRegular_continuousAt (q₀ q₁ p₁ : Pt) (h₁ : q₁ ∈ arakelovJRNbhd C σ hSmooth q₀) :
    ContinuousAt (fun x : Pt × Pt => (arakelovJRRegular C σ hSmooth P A hConnected q₀ x.1).val x.2)
      (q₁, p₁) := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hq := arakelovJRRegular_uniform C σ hSmooth P A hConnected q₀ q₁ h₁ (half_pos hε)
  have hp : ∀ᶠ p in 𝓝 p₁, dist ((arakelovJRRegular C σ hSmooth P A hConnected q₀ q₁).val p)
      ((arakelovJRRegular C σ hSmooth P A hConnected q₀ q₁).val p₁) < ε / 2 :=
    Metric.continuousAt_iff'.mp
      (complexFibreSmoothScalar_continuous C σ hSmooth _).continuousAt _ (half_pos hε)
  filter_upwards [hq.prod_nhds hp] with x hx
  obtain ⟨h1, h2⟩ := hx
  calc dist ((arakelovJRRegular C σ hSmooth P A hConnected q₀ x.1).val x.2)
        ((arakelovJRRegular C σ hSmooth P A hConnected q₀ q₁).val p₁)
      ≤ dist ((arakelovJRRegular C σ hSmooth P A hConnected q₀ x.1).val x.2)
          ((arakelovJRRegular C σ hSmooth P A hConnected q₀ q₁).val x.2) +
        dist ((arakelovJRRegular C σ hSmooth P A hConnected q₀ q₁).val x.2)
          ((arakelovJRRegular C σ hSmooth P A hConnected q₀ q₁).val p₁) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by rw [dist_eq_norm]; exact add_lt_add (h1 x.2) h2
    _ = ε := by ring

/-- `log G(q, p) = -re u_q(p)` off the diagonal. -/
theorem arakelovJR_log_green (q p : Pt) (hpq : p ≠ q) :
    Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q p) = -(u[q] p).re := by
  rw [complexFibreMultiplicativeGreen_apply_of_ne C σ hSmooth P A hConnected q p hpq, Real.log_exp]

/-- The local decomposition `log G(q, p) = -re ψ_{φ₀ q}(p) - re D_q(p)`. -/
theorem arakelovJR_log_green_decomp (q₀ q p : Pt) (hq : q ∈ arakelovJRNbhd C σ hSmooth q₀)
    (hpq : p ≠ q) :
    Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q p) =
      -((arakelovJRPotential C σ hSmooth q₀ ((φ[q₀]) q) p).re +
        ((arakelovJRRegular C σ hSmooth P A hConnected q₀ q).val p).re) := by
  rw [arakelovJR_log_green C σ hSmooth P A hConnected q p hpq,
    arakelovJRRegular_spec C σ hSmooth P A hConnected q₀ q hq p hpq, Complex.sub_re]
  ring

/-- **MJR (2): joint regularity of the Green function** (`ArakelovGreenJointRegularity`), for
every smooth area density on a preconnected `X_σ`. -/
theorem arakelovGreenJointRegularity :
    ArakelovGreenJointRegularity C σ hSmooth P A hConnected := by
  refine ⟨?_, fun p => ?_⟩
  · rintro ⟨q₁, p₁⟩ hx
    have hx' : p₁ ≠ q₁ := fun h => hx h.symm
    have h₁ := arakelovJRNbhd_self C σ hSmooth q₁
    have hcont : ContinuousAt (fun x : Pt × Pt =>
        -((arakelovJRPotential C σ hSmooth q₁ ((φ[q₁]) x.1) x.2).re +
          ((arakelovJRRegular C σ hSmooth P A hConnected q₁ x.1).val x.2).re)) (q₁, p₁) :=
      ((Complex.continuous_re.continuousAt.comp
        (arakelovJRPotential_continuousAt C σ hSmooth q₁ h₁.1 hx')).add
        (Complex.continuous_re.continuousAt.comp
          (arakelovJRRegular_continuousAt C σ hSmooth P A hConnected q₁ q₁ p₁ h₁))).neg
    have hev : (fun x : Pt × Pt =>
        Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected x.1 x.2)) =ᶠ[𝓝 (q₁, p₁)]
        fun x => -((arakelovJRPotential C σ hSmooth q₁ ((φ[q₁]) x.1) x.2).re +
          ((arakelovJRRegular C σ hSmooth P A hConnected q₁ x.1).val x.2).re) := by
      have hne : ∀ᶠ x : Pt × Pt in 𝓝 (q₁, p₁), x.2 ≠ x.1 :=
        (isOpen_ne_fun continuous_snd continuous_fst).mem_nhds hx'
      have hU : ∀ᶠ x : Pt × Pt in 𝓝 (q₁, p₁), x.1 ∈ arakelovJRNbhd C σ hSmooth q₁ :=
        continuousAt_fst.preimage_mem_nhds ((arakelovJRNbhd_isOpen C σ hSmooth q₁).mem_nhds h₁)
      filter_upwards [hne, hU] with x h1 h2
      exact arakelovJR_log_green_decomp C σ hSmooth P A hConnected q₁ x.1 x.2 h2 h1
    exact (hcont.congr hev.symm).continuousWithinAt
  · refine ⟨arakelovJRNbhd C σ hSmooth p, (arakelovJRNbhd_isOpen C σ hSmooth p).mem_nhds
      (arakelovJRNbhd_self C σ hSmooth p), fun x hx => hx.1,
      fun x => -((arakelovJRRegular C σ hSmooth P A hConnected p x.1).val x.2).re, ?_, ?_⟩
    · intro x hx
      exact (Complex.continuous_re.continuousAt.comp
        (arakelovJRRegular_continuousAt C σ hSmooth P A hConnected p x.1 x.2 hx.1)).neg
          |>.continuousWithinAt
    · intro x hx y hy hxy
      have hyx : y ≠ x := fun h => hxy h.symm
      rw [arakelovJR_log_green_decomp C σ hSmooth P A hConnected p x y hx hyx,
        arakelovJRPotential_apply_near C σ hSmooth p _ hy.1
          (ball_subset_closedBall.trans (closedBall_subset_closedBall (by
            linarith [arakelovJRRadius_pos C σ hSmooth p])) hy.2)]
      simp only [chartLogNormAt, chartLogNorm, Complex.neg_re, Complex.ofReal_re]
      rw [norm_sub_rev]
      ring

end Surface
end ArithCoh.Faltings.RiemannRochConstruction
