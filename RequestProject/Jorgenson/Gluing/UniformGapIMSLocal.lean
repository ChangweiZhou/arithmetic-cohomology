module

public import RequestProject.Jorgenson.Gluing.CollarDtNDensityMod
public import RequestProject.Jorgenson.Gluing.NeckTraceMap
public import RequestProject.Jorgenson.Gluing.UniformGapAbstract
public import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance

/-!
# IMS localization in one chart of an AtlasPort surface (T6, (i), R1: the generic layer)

For any line atlas, chart `j` and two chart cutoffs `a, b : 𝓓(target j, ℝ)` with
`a² + (1 − b)² = 1` (the cutoffs `χ_neck = a`, `χ_out = 1 − b`), multiplication of smooth
sections (`cutL`, `cutSec`):

* `dbarCoeff_cutSec_leibniz`: `∂̄(ζ F) = ζ ∂̄F + (∂̄ζ) F` in chart `j` (`localDbar_mul`);
* `ims_dbar_cancel`: `a ∂̄a + (1−b)(−∂̄b) = 0`; `ims_pointwise_two` (from `ims_pointwise`);
* pointwise in **every** chart `i` (transition law of the densities on the pull-back of the
  region `R ⊇ tsupport a ∪ tsupport b`, sections unchanged off it):
  `ims_scalar` (mass split) and `ims_dbar` (`ρ(af) + ρ((1−b)f) ≤ ρ(f) + ε ρ_L²(f)` when
  `|∂̄a|² + |∂̄b|² ≤ ε A` on `R`);
* integrated: **`ims_scalarEnergy`**, **`ims_dbarEnergy`** (partition-weighted sums).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Distributions
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CollarDtN

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.UniformGap

section Cut

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

/-- `cutSec` as a complex-linear map: multiplication by a chart cutoff `ζ` of chart `j`. -/
def cutL (j : 𝔛.ι) (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ)) :
    complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ →ₗ[ℂ]
      complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ where
  toFun f := cutSec 𝔛 f j ζ
  map_add' f g := by
    simp only [cutSec, ← map_add]
    congr 1
    ext z
    change ζ z • complexFibreOriginalLineCoefficient 𝔛 (f + g) j z =
      ζ z • complexFibreOriginalLineCoefficient 𝔛 f j z +
        ζ z • complexFibreOriginalLineCoefficient 𝔛 g j z
    rw [complexFibreOriginalLineCoefficient_add, smul_add]
  map_smul' c f := by
    simp only [cutSec, RingHom.id_apply, ← map_smul]
    congr 1
    ext z
    change ζ z • complexFibreOriginalLineCoefficient 𝔛 (c • f) j z =
      c • (ζ z • complexFibreOriginalLineCoefficient 𝔛 f j z)
    rw [complexFibreOriginalLineCoefficient_smul, smul_eq_mul, Complex.real_smul, Complex.real_smul]
    ring

theorem cutL_apply (j : 𝔛.ι) (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ)) (f) :
    cutL 𝔛 j ζ f = cutSec 𝔛 f j ζ := rfl

/-- The ∂̄-coefficient of a cut-off section in its own chart: the Leibniz rule. -/
theorem dbarCoeff_cutSec_leibniz (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (j : 𝔛.ι)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ)) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 j).target) :
    complexFibreOriginalLineDbarCoefficient 𝔛 (cutSec 𝔛 f j ζ) j z =
      (ζ z : ℂ) * complexFibreOriginalLineDbarCoefficient 𝔛 f j z +
        ArithCoh.Archimedean.localDbar (fun w => (ζ w : ℂ)) z * complexFibreOriginalLineCoefficient 𝔛 f j z := by
  rw [cutSec, complexFibreOriginalLineDbarCoefficient_globalChartTest_self, ArithCoh.Archimedean.chartDbar_apply]
  have hF : DifferentiableAt ℝ (complexFibreOriginalLineCoefficient 𝔛 f j) z :=
    ((complexFibreOriginalLineCoefficient_contDiffOn 𝔛 f j).differentiableOn (by simp)).differentiableAt
      ((complexFibreLineFrameChart 𝔛 j).open_target.mem_nhds hz)
  have hζ : DifferentiableAt ℝ (fun w => (ζ w : ℂ)) z :=
    (Complex.ofRealCLM.differentiable.comp (ζ.contDiff.differentiable (by simp))) z
  have e : (complexFibreLocalizedChartTest 𝔛 f j ζ : ℂ → ℂ) =
      fun w => (ζ w : ℂ) * complexFibreOriginalLineCoefficient 𝔛 f j w := by
    funext w
    change ζ w • complexFibreOriginalLineCoefficient 𝔛 f j w = _
    rw [Complex.real_smul]
  rw [e, ArithCoh.Archimedean.localDbar_mul hζ hF, complexFibreOriginalLineDbarCoefficient_eq_localDbar 𝔛 f j hz]
  ring

/-! ### The pointwise algebra -/

theorem localDbar_ofReal' {F : ℂ → ℝ} {z : ℂ} {L : ℂ →L[ℝ] ℝ} (h : HasFDerivAt F L z) :
    ArithCoh.Archimedean.localDbar (fun w => (F w : ℂ)) z =
      (2 : ℂ)⁻¹ * ((L 1 : ℂ) + Complex.I * (L Complex.I : ℂ)) := by
  have h' : HasFDerivAt (fun w => (F w : ℂ)) (Complex.ofRealCLM.comp L) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z h
  simp only [ArithCoh.Archimedean.localDbar, h'.fderiv, ArithCoh.Archimedean.dbarCoefficient_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]

/-- **`Σ χᵢ ∂̄χᵢ = 0`** for `χ₁ = a`, `χ₂ = 1 − b` with `a² + (1−b)² = 1`. -/
theorem ims_dbar_cancel {a b : ℂ → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (hsum : ∀ w, a w ^ 2 + (1 - b w) ^ 2 = 1) (z : ℂ) :
    (a z : ℂ) * ArithCoh.Archimedean.localDbar (fun w => (a w : ℂ)) z +
      ((1 - b z : ℝ) : ℂ) * (-ArithCoh.Archimedean.localDbar (fun w => (b w : ℂ)) z) = 0 := by
  set La := fderiv ℝ a z
  set Lb := fderiv ℝ b z
  have hA : HasFDerivAt a La z := (ha z).hasFDerivAt
  have hB : HasFDerivAt b Lb z := (hb z).hasFDerivAt
  have hG : HasFDerivAt (fun w => a w * a w + (1 - b w) * (1 - b w))
      (a z • La + a z • La + ((1 - b z) • (-Lb) + (1 - b z) • (-Lb))) z := by
    have h1 := hA.mul hA
    have h2 : HasFDerivAt (fun w => 1 - b w) (-Lb) z := by
      simpa using (hasFDerivAt_const (1 : ℝ) z).sub hB
    have h3 := h2.mul h2
    exact h1.add h3
  have hc : (fun w => a w * a w + (1 - b w) * (1 - b w)) = fun _ => (1 : ℝ) := by
    funext w; linear_combination hsum w
  rw [hc] at hG
  have h0 := (hasFDerivAt_const (1 : ℝ) z).unique hG
  have hv : ∀ v, a z * La v = (1 - b z) * Lb v := by
    intro v
    have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h0
    simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, smul_eq_mul] at this
    linarith
  rw [localDbar_ofReal' hA, localDbar_ofReal' hB]
  have e1 := hv 1
  have e2 := hv Complex.I
  apply Complex.ext <;> simp <;> nlinarith [e1, e2]

/-- **The pointwise IMS identity for two cutoffs** `χ₁ = x`, `χ₂ = 1 − y`. -/
theorem ims_pointwise_two {x y : ℝ} {dx dy F D : ℂ} (hsum : x ^ 2 + (1 - y) ^ 2 = 1)
    (hd : (x : ℂ) * dx + ((1 - y : ℝ) : ℂ) * (-dy) = 0) :
    Complex.normSq ((x : ℂ) * D + dx * F) + Complex.normSq (((1 - y : ℝ) : ℂ) * D + (-dy) * F) =
      Complex.normSq D + Complex.normSq F * (Complex.normSq dx + Complex.normSq dy) := by
  have h := ims_pointwise (Finset.univ : Finset (Fin 2)) ![x, 1 - y] ![dx, -dy] D F
    (by simpa [Fin.sum_univ_two] using hsum) (by simpa [Fin.sum_univ_two] using hd)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  simp only [Complex.normSq_eq_norm_sq, norm_neg] at h ⊢
  linarith

theorem normSq_mul_ofReal_add (x : ℝ) (F : ℂ) :
    Complex.normSq ((x : ℂ) * F) = x ^ 2 * Complex.normSq F := by
  rw [Complex.normSq_mul, Complex.normSq_ofReal]; ring

end Cut

/-! ### The pointwise densities of the two localized sections -/

section Density

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  {j : 𝔛.ι} (a b : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ))
  (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)

theorem scalarDensity_nonneg' (g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι)
    (z : ℂ) : 0 ≤ complexFibreLineScalarEnergyDensity 𝔛 A H g i z := by
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target
  · exact mul_nonneg (A.positive i z hz).le (mul_nonneg (H.positive i z hz).le
      (Complex.normSq_nonneg _))
  · rw [region_scalarDensity_zero_off H A g i z hz]

/-- Chart `j`, mass: `ρ(a f) + ρ((1−b) f) = ρ(f)`. -/
theorem ims_scalar_chart (hsum : ∀ w, a w ^ 2 + (1 - b w) ^ 2 = 1) (w : ℂ) :
    complexFibreLineScalarEnergyDensity 𝔛 A H (cutSec 𝔛 f j a) j w +
      complexFibreLineScalarEnergyDensity 𝔛 A H (f - cutSec 𝔛 f j b) j w =
      complexFibreLineScalarEnergyDensity 𝔛 A H f j w := by
  simp only [complexFibreLineScalarEnergyDensity, coeff_sub', coeff_cutSec_self]
  have e : complexFibreOriginalLineCoefficient 𝔛 f j w -
      (b w : ℂ) * complexFibreOriginalLineCoefficient 𝔛 f j w =
      ((1 - b w : ℝ) : ℂ) * complexFibreOriginalLineCoefficient 𝔛 f j w := by push_cast; ring
  rw [e, normSq_mul_ofReal_add, normSq_mul_ofReal_add]
  have := hsum w
  linear_combination (A.weight j w * H.weight j w *
    Complex.normSq (complexFibreOriginalLineCoefficient 𝔛 f j w)) * this

/-- Chart `j`, energy: `ρ(a f) + ρ((1−b) f) = ρ(f) + H |F|² (|∂̄a|² + |∂̄b|²)`. -/
theorem ims_dbar_chart (hsum : ∀ w, a w ^ 2 + (1 - b w) ^ 2 = 1) {w : ℂ}
    (hw : w ∈ (complexFibreLineFrameChart 𝔛 j).target) :
    complexFibreLineDbarEnergyDensity 𝔛 H (cutSec 𝔛 f j a) j w +
      complexFibreLineDbarEnergyDensity 𝔛 H (f - cutSec 𝔛 f j b) j w =
      complexFibreLineDbarEnergyDensity 𝔛 H f j w +
        H.weight j w * Complex.normSq (complexFibreOriginalLineCoefficient 𝔛 f j w) *
          (Complex.normSq (ArithCoh.Archimedean.localDbar (fun v => (a v : ℂ)) w) +
            Complex.normSq (ArithCoh.Archimedean.localDbar (fun v => (b v : ℂ)) w)) := by
  simp only [complexFibreLineDbarEnergyDensity, dbarCoeff_sub',
    dbarCoeff_cutSec_leibniz 𝔛 f j a hw, dbarCoeff_cutSec_leibniz 𝔛 f j b hw]
  set D := complexFibreOriginalLineDbarCoefficient 𝔛 f j w
  set F := complexFibreOriginalLineCoefficient 𝔛 f j w
  set da := ArithCoh.Archimedean.localDbar (fun v => (a v : ℂ)) w
  set db := ArithCoh.Archimedean.localDbar (fun v => (b v : ℂ)) w
  have e : D - ((b w : ℂ) * D + db * F) = ((1 - b w : ℝ) : ℂ) * D + (-db) * F := by
    push_cast; ring
  rw [e]
  have hd := ims_dbar_cancel (a.contDiff.differentiable (by simp))
    (b.contDiff.differentiable (by simp)) hsum w
  have key := ims_pointwise_two (hsum w) hd (D := D) (F := F)
  linear_combination H.weight j w * key

variable {R : Set ℂ} (hRt : R ⊆ (complexFibreLineFrameChart 𝔛 j).target)
  (haR : tsupport a ⊆ R) (hbR : tsupport b ⊆ R)

include haR hbR in
theorem ims_scalar_off {i : 𝔛.ι} {z : ℂ} (hz : z ∉ regionPull 𝔛 j R i) :
    complexFibreLineScalarEnergyDensity 𝔛 A H (cutSec 𝔛 f j a) i z +
      complexFibreLineScalarEnergyDensity 𝔛 A H (f - cutSec 𝔛 f j b) i z =
      complexFibreLineScalarEnergyDensity 𝔛 A H f i z := by
  have h1 := (cutSec_supp 𝔛 f j a haR i z hz).1
  have h2 := (cutSec_supp 𝔛 f j b hbR i z hz).1
  simp only [complexFibreLineScalarEnergyDensity, coeff_sub', h1, h2, sub_zero,
    Complex.normSq_zero, mul_zero, zero_add]

include haR hbR in
theorem ims_dbar_off {i : 𝔛.ι} {z : ℂ} (hz : z ∉ regionPull 𝔛 j R i) :
    complexFibreLineDbarEnergyDensity 𝔛 H (cutSec 𝔛 f j a) i z +
      complexFibreLineDbarEnergyDensity 𝔛 H (f - cutSec 𝔛 f j b) i z =
      complexFibreLineDbarEnergyDensity 𝔛 H f i z := by
  have h1 := (cutSec_supp 𝔛 f j a haR i z hz).2
  have h2 := (cutSec_supp 𝔛 f j b hbR i z hz).2
  simp only [complexFibreLineDbarEnergyDensity, dbarCoeff_sub', h1, h2, sub_zero,
    Complex.normSq_zero, mul_zero, zero_add]

include hRt haR hbR in
/-- **Mass split, pointwise in every chart.** -/
theorem ims_scalar (hsum : ∀ w, a w ^ 2 + (1 - b w) ^ 2 = 1) (i : 𝔛.ι) (z : ℂ) :
    complexFibreLineScalarEnergyDensity 𝔛 A H (cutSec 𝔛 f j a) i z +
      complexFibreLineScalarEnergyDensity 𝔛 A H (f - cutSec 𝔛 f j b) i z =
      complexFibreLineScalarEnergyDensity 𝔛 A H f i z := by
  by_cases hz : z ∈ regionPull 𝔛 j R i
  · rw [complexFibreLineScalarEnergyDensity_transition 𝔛 A H _ i j hz.1,
      complexFibreLineScalarEnergyDensity_transition 𝔛 A H _ i j hz.1,
      complexFibreLineScalarEnergyDensity_transition 𝔛 A H _ i j hz.1, ← mul_add,
      ims_scalar_chart A H a b f hsum]
  · exact ims_scalar_off A H a b f haR hbR hz

include hRt haR hbR in
/-- **The IMS inequality, pointwise in every chart**: if `|∂̄a|² + |∂̄b|² ≤ ε A` on `R`. -/
theorem ims_dbar (hsum : ∀ w, a w ^ 2 + (1 - b w) ^ 2 = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hbd : ∀ w ∈ R, Complex.normSq (ArithCoh.Archimedean.localDbar (fun v => (a v : ℂ)) w) +
        Complex.normSq (ArithCoh.Archimedean.localDbar (fun v => (b v : ℂ)) w) ≤
          ε * A.weight j w) (i : 𝔛.ι) (z : ℂ) :
    complexFibreLineDbarEnergyDensity 𝔛 H (cutSec 𝔛 f j a) i z +
      complexFibreLineDbarEnergyDensity 𝔛 H (f - cutSec 𝔛 f j b) i z ≤
      complexFibreLineDbarEnergyDensity 𝔛 H f i z +
        ε * complexFibreLineScalarEnergyDensity 𝔛 A H f i z := by
  by_cases hz : z ∈ regionPull 𝔛 j R i
  · set T := (complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)
    have hwR : T z ∈ R := hz.2
    have hw := hRt hwR
    rw [complexFibreLineDbarEnergyDensity_transition 𝔛 H _ i j hz.1,
      complexFibreLineDbarEnergyDensity_transition 𝔛 H _ i j hz.1,
      complexFibreLineDbarEnergyDensity_transition 𝔛 H _ i j hz.1,
      complexFibreLineScalarEnergyDensity_transition 𝔛 A H _ i j hz.1, ← mul_add,
      ims_dbar_chart H a b f hsum hw]
    have hH := (H.positive j _ hw).le
    have hb := hbd _ hwR
    have hN := Complex.normSq_nonneg (complexFibreOriginalLineCoefficient 𝔛 f j (T z))
    have hT := Complex.normSq_nonneg (deriv T z)
    have h3 : H.weight j (T z) * Complex.normSq (complexFibreOriginalLineCoefficient 𝔛 f j (T z)) *
        (Complex.normSq (ArithCoh.Archimedean.localDbar (fun v => (a v : ℂ)) (T z)) +
          Complex.normSq (ArithCoh.Archimedean.localDbar (fun v => (b v : ℂ)) (T z))) ≤
        ε * complexFibreLineScalarEnergyDensity 𝔛 A H f j (T z) := by
      unfold complexFibreLineScalarEnergyDensity
      have := mul_le_mul_of_nonneg_left hb (mul_nonneg hH hN)
      linarith
    nlinarith
  · rw [ims_dbar_off H a b f haR hbR hz]
    have := scalarDensity_nonneg' A H f i z
    nlinarith

variable (P : ComplexFibreFiniteFramePartition 𝔛)

include hRt haR hbR in
/-- **Mass split of the integrated `L²` energies.** -/
theorem ims_scalarEnergy (hsum : ∀ w, a w ^ 2 + (1 - b w) ^ 2 = 1) :
    complexFibreIntegratedScalarEnergy 𝔛 P A H (cutSec 𝔛 f j a) +
      complexFibreIntegratedScalarEnergy 𝔛 P A H (f - cutSec 𝔛 f j b) =
      complexFibreIntegratedScalarEnergy 𝔛 P A H f := by
  unfold complexFibreIntegratedScalarEnergy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_add (complexFibreSupportedScalarEnergyDensity_integrable 𝔛 P A H _ i)
    (complexFibreSupportedScalarEnergyDensity_integrable 𝔛 P A H _ i)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [complexFibreSupportedScalarEnergyDensity]
  rw [← mul_add, ims_scalar A H a b f hRt haR hbR hsum]

include hRt haR hbR in
/-- **The integrated IMS inequality** `E(af) + E((1−b)f) ≤ E(f) + ε ‖f‖²`. -/
theorem ims_dbarEnergy (hsum : ∀ w, a w ^ 2 + (1 - b w) ^ 2 = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hbd : ∀ w ∈ R, Complex.normSq (ArithCoh.Archimedean.localDbar (fun v => (a v : ℂ)) w) +
        Complex.normSq (ArithCoh.Archimedean.localDbar (fun v => (b v : ℂ)) w) ≤
          ε * A.weight j w) :
    complexFibreIntegratedDbarEnergy 𝔛 P H (cutSec 𝔛 f j a) +
      complexFibreIntegratedDbarEnergy 𝔛 P H (f - cutSec 𝔛 f j b) ≤
      complexFibreIntegratedDbarEnergy 𝔛 P H f +
        ε * complexFibreIntegratedScalarEnergy 𝔛 P A H f := by
  unfold complexFibreIntegratedDbarEnergy complexFibreIntegratedScalarEnergy
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← integral_add (complexFibreSupportedDbarEnergyDensity_integrable 𝔛 P H _ i)
    (complexFibreSupportedDbarEnergyDensity_integrable 𝔛 P H _ i), ← integral_const_mul,
    ← integral_add (complexFibreSupportedDbarEnergyDensity_integrable 𝔛 P H _ i)
    ((complexFibreSupportedScalarEnergyDensity_integrable 𝔛 P A H _ i).const_mul ε)]
  refine integral_mono ((complexFibreSupportedDbarEnergyDensity_integrable 𝔛 P H _ i).add
    (complexFibreSupportedDbarEnergyDensity_integrable 𝔛 P H _ i))
    ((complexFibreSupportedDbarEnergyDensity_integrable 𝔛 P H _ i).add
    ((complexFibreSupportedScalarEnergyDensity_integrable 𝔛 P A H _ i).const_mul ε)) fun z => ?_
  simp only [complexFibreSupportedScalarEnergyDensity, complexFibreSupportedDbarEnergyDensity]
  have hw := complexFibrePartitionChartWeight_nonneg 𝔛 P i z
  have := mul_le_mul_of_nonneg_left (ims_dbar A H a b f hRt haR hbR hsum hε hbd i.val z) hw
  nlinarith

end Density

end ArithCoh.Jorgenson.Gluing.UniformGap
