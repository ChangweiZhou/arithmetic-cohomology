module

public import RequestProject.Jorgenson.JoLu.ScalarExtIsoMap

/-!
# Scalar exterior isometry, part 3: the traces

At twist `0` the trace normalization `factor n = √(max 1 |n|)` is even in `n`, and the inversion
`w ↦ τ/w` reflects the modes `n ↦ −n` with the phase `e^{-i n arg τ}` (no spin frame):

* `fourierCoeffOn_reflect₀`, `circleCoeff_inversion₀`:
  `circleCoeff r (w ↦ F(t/w)) n = e^{-i n arg t} circleCoeff ρ F (−n)` for `|t| = r ρ`;
* `tLin K₁ K₂`: the real-linear transfer of energy sections; `extE` with the concrete cutoffs;
* `sU τ`: the unitary capped → fibre trace identification
  `(φ₁, φ₂) ↦ (M_{−, p} φ₂, φ₁)`, `p n = e^{-i n arg τ}`;
* **`transfer_γ_eq₀`**: at the matched radii `ρ₂ = r₀`, `|τ|/ρ₁ = r₀`, the twist-`0` capped
  traces of `E f` are `sU⁻¹` of the fibre traces of `f`.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold Real
open Set Filter MeasureTheory Function
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.ExteriorTransfer
open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.JoLu.ScalarForms

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarExtIso

/-! ### Fourier coefficients under the inversion, twist `0` -/

/-- **Fourier coefficients of a reflected periodic function.** -/
theorem fourierCoeffOn_reflect₀ (k : ℝ → ℂ) (hk : Continuous k) (hper : Periodic k (π - -π))
    (α : ℝ) (n : ℤ) :
    fourierCoeffOn neg_pi_lt_pi (fun θ => k (α - θ)) n =
      Complex.exp (-(n : ℂ) * α * Complex.I) * fourierCoeffOn neg_pi_lt_pi k (-n) := by
  rw [fourierCoeffOn_eq, fourierCoeffOn_eq]
  set H : ℝ → ℂ := fun φ => Complex.exp (-(n : ℂ) * α * Complex.I) * (fchar (-n) φ * k φ)
    with hH
  have hpt : ∀ θ : ℝ, fchar n θ • k (α - θ) = H (α - θ) := by
    intro θ
    simp only [hH, smul_eq_mul, fchar_eq_exp]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hHp : Periodic H (π - -π) := by
    intro φ
    simp only [hH]
    rw [fchar_periodic (-n) φ, hper φ]
  simp_rw [hpt]
  rw [intervalIntegral.integral_comp_sub_left H α]
  have e1 : α - -π = (α - π) + (π - -π) := by ring
  have e2 : π = -π + (π - -π) := by ring
  have hshift := hHp.intervalIntegral_add_eq (α - π) (-π)
  rw [e1, hshift, ← e2]
  simp only [hH, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]
  simp only [Complex.real_smul]
  ring

/-- **The circle coefficients under the inversion `w ↦ t/w`, twist `0`.** -/
theorem circleCoeff_inversion₀ (F : ℂ → ℂ) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (t : ℂ)
    (ht : ‖t‖ = r * ρ) (hF : Continuous fun φ : ℝ => F (cyl (Real.log ρ) φ)) (n : ℤ) :
    circleCoeff r (fun w => F (t / w)) n =
      Complex.exp (-(n : ℂ) * Complex.arg t * Complex.I) * circleCoeff ρ F (-n) := by
  unfold circleCoeff
  have hfun : (fun θ : ℝ => F (t / cyl (Real.log r) θ)) =
      fun θ : ℝ => F (cyl (Real.log ρ) ((Complex.arg t : ℝ) - θ)) := by
    funext θ
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hE : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hz : t / cyl (Real.log r) θ = cyl (Real.log ρ) ((Complex.arg t : ℝ) - θ) := by
      rw [cyl_log _ _ hr, cyl_log _ _ hρ]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I t, ht]
      push_cast
      rw [sub_mul, Complex.exp_sub]
      field_simp
    rw [hz]
  rw [hfun]
  exact fourierCoeffOn_reflect₀ _ hF (fun φ => by rw [cyl_periodic]) _ n

/-! ### The phase and the trace identification -/

/-- The trace phase `p n = e^{-i n arg τ}`. -/
def phase₀ (τ : Parameter) (n : ℤ) : ℂ :=
  Complex.exp (-(n : ℂ) * (Complex.arg τ.value : ℝ) * Complex.I)

theorem norm_phase₀ (τ : Parameter) (n : ℤ) : ‖phase₀ τ n‖ = 1 := by
  rw [phase₀, show -(n : ℂ) * (Complex.arg τ.value : ℝ) * Complex.I =
      ((-(n : ℝ) * Complex.arg τ.value : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- **The capped → fibre trace identification** at twist `0`:
`(φ₁, φ₂) ↦ (M_{−, p} φ₂, φ₁)` (fibre inner circle, fibre outer circle). -/
def sU (τ : Parameter) : TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace :=
  swapRelabel (realifyIso (modeRelabel (Equiv.refl ℤ) norm_one_phase))
    (realifyIso (modeRelabel (Equiv.neg ℤ) (norm_phase₀ τ)))

theorem traceWeight_neg (n : ℤ) : traceWeight (((-n : ℤ) : ℝ) + 0) = traceWeight ((n : ℝ) + 0) := by
  unfold traceWeight
  push_cast
  rw [add_zero, add_zero, abs_neg]

/-! ### The real-linear transfer and the traces -/

section Trace

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) {τ : Parameter} (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) (L : ℝ)

/-- Smooth energy sections of the scalar fibre. -/
abbrev FibES :=
  ComplexFibreLineEnergySection (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
    (plumbingPartition B τ S hcharts hfirst hsecond A) (flatScalarArea B τ S hcharts hfirst hsecond A)
    (plumbingUnitMetric B τ S hcharts hfirst hsecond A)

/-- Smooth energy sections of the scalar matched capped base. -/
abbrev CapES :=
  ComplexFibreLineEnergySection (CitedInputs.baseLineAtlas S hcharts A)
    (CitedInputs.basePartition S hcharts A) (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L)
    (CitedInputs.baseUnitMetric S hcharts A)

variable (K₁ K₂ : TransferCutoff τ)

/-- **The real-linear scalar transfer** of energy sections. -/
def tLin : FibES B S hcharts hfirst hsecond A (τ := τ) →ₗ[ℝ] CapES B S hcharts A e₁ e₂ he₁ he₂ L where
  toFun f := (complexFibreLineEnergySectionEquiv _ _ _ _).symm
    (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ K₁ K₂
      (complexFibreLineEnergySectionEquiv _ _ _ _ f))
  map_add' f g := by
    rw [map_add, map_add, map_add]
  map_smul' r f := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r f, map_smul, map_smul, map_smul]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) r _).symm

theorem equiv_tLin (f : FibES B S hcharts hfirst hsecond A (τ := τ)) :
    complexFibreLineEnergySectionEquiv _ _ _ _
        (tLin B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L K₁ K₂ f) =
      tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ K₁ K₂
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) :=
  LinearEquiv.apply_symm_apply _ _

variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

/-- **The scalar exterior transfer with the concrete cutoffs.** -/
abbrev extE₀ :=
  tLin B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L (firstCut τ h₁ h₁₂ h₂) (secondCut τ h₁ h₁₂ h₂)

variable {r₀ : ℝ} (hr₁ : Real.sqrt 2 * capRadius L < r₀) (hr₂ : r₀ < 1 / 4)

theorem factor_zero {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
    {𝔛 : LineAtlas 𝔐} (c : NeckCircle 𝔛) (hc : c.τ = 0) (n : ℤ) :
    c.factor n = Real.sqrt (traceWeight ((n : ℝ) + 0)) := by
  rw [NeckCircle.factor, hc, Real.rpow_zero, mul_one]

/-- **The first cap trace is the fibre outer trace** (`r₀ = ρ₂`). -/
theorem traceCoord_first₀ (e₂' : ρ₂ = r₀) (f : FSec B S hcharts hfirst hsecond A (τ := τ))
    (n : ℤ) :
    traceCoord (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).c₁
        (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ (firstCut τ h₁ h₁₂ h₂) K₂ f) n =
      traceCoord (plumbingScalarTwoCircleCut B τ S hcharts hfirst hsecond A ρ₁ ρ₂ h₁ h₁₂ h₂).c₂
        f n := by
  subst e₂'
  have hρ₂ : 0 < ρ₂ := by linarith [(mid_props τ h₁ h₁₂ h₂).2.2.2]
  unfold traceCoord
  rw [factor_zero _ rfl, factor_zero _ rfl]
  congr 1
  apply circleCoeff_congr
  intro θ
  have hn := norm_cyl_log hρ₂ θ
  change complexFibreOriginalLineCoefficient (CitedInputs.baseLineAtlas S hcharts A) _ e₁
    (cyl (Real.log ρ₂) θ) = nC B S hcharts hfirst hsecond A f (cyl (Real.log ρ₂) θ)
  rw [coeff_tSec_first B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ f _ K₂ (by rw [hn]; linarith),
    sC₁, firstCut_one τ h₁ h₁₂ h₂ (by rw [hn]; linarith [(mid_props τ h₁ h₁₂ h₂).2.1])]
  simp

/-- **The fibre inner trace is the second cap trace, reflected** (`r₀ = |τ|/ρ₁`). -/
theorem traceCoord_second₀ (e₁' : ‖τ.value‖ / ρ₁ = r₀) (f : FSec B S hcharts hfirst hsecond A (τ := τ))
    (n : ℤ) :
    traceCoord (plumbingScalarTwoCircleCut B τ S hcharts hfirst hsecond A ρ₁ ρ₂ h₁ h₁₂ h₂).c₁ f n =
      phase₀ τ n *
        traceCoord (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).c₂
          (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ K₁ (secondCut τ h₁ h₁₂ h₂) f) (-n) := by
  obtain ⟨m1, m2, m3, hρ₁⟩ := mid_props τ h₁ h₁₂ h₂
  obtain ⟨s1, s2, s3, s4⟩ := second_radii τ h₁ h₁₂ h₂
  have ht : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  have hr₀ : 0 < r₀ := by rw [← e₁']; exact div_pos ht hρ₁
  unfold traceCoord
  have hcongr : circleCoeff r₀
      (complexFibreOriginalLineCoefficient (CitedInputs.baseLineAtlas S hcharts A)
        (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ K₁ (secondCut τ h₁ h₁₂ h₂) f) e₂) (-n) =
      circleCoeff r₀ (fun w => nC B S hcharts hfirst hsecond A f (τ.value / w)) (-n) := by
    apply circleCoeff_congr
    intro θ
    have hn := norm_cyl_log hr₀ θ
    rw [coeff_tSec_second B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ f K₁ _
      (by rw [hn]; linarith), sC₂, secondCut_one τ h₁ h₁₂ h₂ (by rw [hn, ← e₁']; linarith)]
    simp
  have hinv := circleCoeff_inversion₀ (nC B S hcharts hfirst hsecond A f) hr₀ hρ₁ τ.value
    (by rw [← e₁']; field_simp)
    (continuous_coeff_cyl (plumbingScalarTwoCircleCut B τ S hcharts hfirst hsecond A ρ₁ ρ₂ h₁ h₁₂
      h₂).c₁ f) (-n)
  change ((NeckCircle.factor (plumbingScalarTwoCircleCut B τ S hcharts hfirst hsecond A ρ₁ ρ₂ h₁
      h₁₂ h₂).c₁ n : ℝ) : ℂ) * circleCoeff ρ₁ (nC B S hcharts hfirst hsecond A f) n =
    phase₀ τ n * (((NeckCircle.factor (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).c₂
        (-n) : ℝ) : ℂ) *
      circleCoeff r₀ (complexFibreOriginalLineCoefficient (CitedInputs.baseLineAtlas S hcharts A)
        (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ K₁ (secondCut τ h₁ h₁₂ h₂) f) e₂) (-n))
  rw [hcongr, hinv, neg_neg, factor_zero _ rfl, factor_zero _ rfl, traceWeight_neg]
  have hexp : phase₀ τ n * Complex.exp (-((-n : ℤ) : ℂ) * (Complex.arg τ.value : ℝ) * Complex.I) =
      1 := by
    rw [phase₀, ← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
  set C := circleCoeff ρ₁ (nC B S hcharts hfirst hsecond A f) n
  set a : ℂ := ((Real.sqrt (traceWeight ((n : ℝ) + 0)) : ℝ) : ℂ)
  calc a * C = a * C * (phase₀ τ n * Complex.exp (-((-n : ℤ) : ℂ) * (Complex.arg τ.value : ℝ) *
      Complex.I)) := by rw [hexp, mul_one]
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **`γ_eq` at twist `0`**: the capped traces of `E f` are `sU⁻¹` of the fibre traces of `f`,
at the matched radii. -/
theorem transfer_γ_eq₀ (e₂' : ρ₂ = r₀) (e₁' : ‖τ.value‖ / ρ₁ = r₀)
    (f : FibES B S hcharts hfirst hsecond A (τ := τ)) :
    (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).γ
        (gReal (CitedInputs.basePartition S hcharts A)
          (extE₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ f)) =
      (sU τ).symm ((scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).γ
        (gReal (plumbingPartition B τ S hcharts hfirst hsecond A) f)) := by
  apply (sU τ).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change realifyIso (modeRelabel (Equiv.neg ℤ) (norm_phase₀ τ))
        (neckTraceReal (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).c₂ _ _ _
          (gReal (CitedInputs.basePartition S hcharts A)
            (extE₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ f))) =
      neckTraceReal (plumbingScalarTwoCircleCut B τ S hcharts hfirst hsecond A ρ₁ ρ₂ h₁ h₁₂ h₂).c₁
        _ _ _ (gReal (plumbingPartition B τ S hcharts hfirst hsecond A) f)
    rw [gReal_apply, gReal_apply, neckTraceReal_ofSmooth, neckTraceReal_ofSmooth,
      realifyIso_apply, down_up]
    congr 1
    ext n
    rw [modeRelabel_apply, traceSmooth_apply, traceSmooth_apply, Equiv.neg_apply]
    change _ = traceCoord _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) n
    rw [traceCoord_second₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L (firstCut τ h₁ h₁₂ h₂)
      h₁ h₁₂ h₂ hr₁ hr₂ e₁' _ n]
    exact congrArg (fun g => phase₀ τ n * traceCoord _ g (-n))
      (equiv_tLin B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L _ _ f)
  · change realifyIso (modeRelabel (Equiv.refl ℤ) norm_one_phase)
        (neckTraceReal (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).c₁ _ _ _
          (gReal (CitedInputs.basePartition S hcharts A)
            (extE₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ f))) =
      neckTraceReal (plumbingScalarTwoCircleCut B τ S hcharts hfirst hsecond A ρ₁ ρ₂ h₁ h₁₂ h₂).c₂
        _ _ _ (gReal (plumbingPartition B τ S hcharts hfirst hsecond A) f)
    rw [gReal_apply, gReal_apply, neckTraceReal_ofSmooth, neckTraceReal_ofSmooth,
      realifyIso_apply, down_up]
    congr 1
    ext n
    rw [modeRelabel_apply, traceSmooth_apply, traceSmooth_apply, Equiv.refl_apply, one_mul]
    change traceCoord _ (complexFibreLineEnergySectionEquiv _ _ _ _
      (extE₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ f)) n = _
    rw [equiv_tLin]
    exact traceCoord_first₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L (secondCut τ h₁ h₁₂ h₂)
      h₁ h₁₂ h₂ hr₁ hr₂ e₂' _ n

end Trace

end ArithCoh.Jorgenson.JoLu.ScalarExtIso
