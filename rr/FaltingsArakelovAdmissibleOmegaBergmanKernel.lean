import FaltingsArakelovAdmissibleOmegaBergmanJoint
import FaltingsArakelovAdmissibleOmegaBergmanCalculus
import FaltingsArakelovAdmissibleOmegaBergman

/-! # MBerg step (3b): `θ_w = ∂_z ∂̄_w log G(·, w)` is a global holomorphic one-form

Fix a regularization `(N, H)` in the canonical chart `φ = z_x` and `w ∈ N`, with pole
`q_w = φ⁻¹ w`. Put `η(p) = ∂̄_{w'} log G(p, φ⁻¹ w')` at `w' = w` (a function of the point `p`,
so its chart representatives are automatically compatible). In a frame chart `φ_j`:
* away from `q_w`, the coefficient is `∂_z (η ∘ φ_j⁻¹)`, which equals
  `∂_z ∂̄_w log G(φ_j⁻¹ z, φ⁻¹ w)` and is holomorphic (MBerg step (2) applied to the jointly
  smooth `log G`, rr/FaltingsArakelovAdmissibleOmegaBergmanJoint.lean);
* at `q_w`, it is `∂_z ∂̄_w H(T z, w) · T'(z)` with `T = φ ∘ φ_j⁻¹`; near `q_w` both formulas
  agree, because `log G = log |w - z| + H` and `∂_z ∂̄_w log |w - z| = 0`.

`arakelovBergmanKernelForm`: these coefficients form an actual holomorphic one-form, and
`arakelovBergmanKernelForm_val_chart`: its chart-`x` coefficient on `N` is `∂_z ∂̄_w H(·, w)`.

The only hypothesis is the off-diagonal joint continuity part of `ArakelovGreenJointRegularity`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped Topology Classical ContDiff ComplexConjugate
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance arakelovOmegaBKPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance arakelovOmegaBKPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
local instance arakelovOmegaBKPointT2 :
    T2Space (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPoint_t2Space C.toProjectiveFlatRelativeCurve σ

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "Ix" => ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ
  (SheafOfModules.unit C.X.ringCatSheaf)
local notation "Φ" => complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf)
local notation "ix" => complexFibreCanonicalUnitFrameChart C.toProjectiveFlatRelativeCurve σ

variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

local notation "GA" => complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth P A
  hConnected
local notation "VA" => Measure.real (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve
  σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ

/-- `log G(φ_j⁻¹ z, φ⁻¹ w)` in the chart pair `(j, x)`. -/
def arakelovBergL (x : Pt) (j : Ix) (p : ℂ × ℂ) : ℝ :=
  Real.log (GA ((Φ j).symm p.1) ((Φ (ix x)).symm p.2))

/-- `η(p) = ∂̄_{w'} log G(p, φ⁻¹ w')` at `w`. -/
def arakelovBergEta (x : Pt) (w : ℂ) (p : Pt) : ℂ :=
  localDbar (fun w' => ((Real.log (GA p ((Φ (ix x)).symm w')) : ℝ) : ℂ)) w

/-- The chart coefficients of `θ_w`. -/
def arakelovBergCoeff (x : Pt) (H : ℂ × ℂ → ℝ) (w : ℂ) (j : Ix) (z : ℂ) : ℂ :=
  if z ∈ (Φ j).target then
    if (Φ j).symm z = (Φ (ix x)).symm w then
      arakelovMixedWirtinger (fun p => (H p : ℂ)) (((Φ j).symm.trans (Φ (ix x))) z, w) *
        deriv ((Φ j).symm.trans (Φ (ix x))) z
    else localDpartial (fun z' => arakelovBergEta C σ hSmooth P A hConnected x w ((Φ j).symm z')) z
  else 0

/-- The off-diagonal joint continuity part of `ArakelovGreenJointRegularity`. -/
def ArakelovGreenOffDiagonalContinuity : Prop :=
  ContinuousOn (fun q : Pt × Pt => Real.log (GA q.1 q.2)) {q : Pt × Pt | q.1 ≠ q.2}

variable {C σ hSmooth P A hConnected}

section Kernel

theorem arakelovBergL_contDiffAt (hJ1 : ArakelovGreenOffDiagonalContinuity C σ hSmooth P A hConnected) {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ} (hw : w ∈ N) (j : Ix) {z : ℂ} (hz : z ∈ (Φ j).target)
    (hne : (Φ j).symm z ≠ (Φ (ix x)).symm w) :
    ContDiffAt ℝ ∞ (fun p => ((arakelovBergL C σ hSmooth P A hConnected x j p : ℝ) : ℂ)) (z, w) :=
  (Complex.ofRealCLM.contDiff.contDiffAt).comp _
    (arakelovGreenLog_jointContDiffAt C σ hSmooth P A hConnected hJ1 j (ix x) hz (hR.2.1 hw) hne)

/-- Off the pole, `∂_z (η ∘ φ_j⁻¹) = ∂_z ∂̄_w log G(φ_j⁻¹ ·, φ⁻¹ w)`. -/
theorem arakelovBergEta_dpartial_eq {x : Pt} {w : ℂ} (j : Ix) {z : ℂ}
    (hL : ContDiffAt ℝ 2 (fun p => ((arakelovBergL C σ hSmooth P A hConnected x j p : ℝ) : ℂ)) (z, w)) :
    localDpartial (fun z' => arakelovBergEta C σ hSmooth P A hConnected x w ((Φ j).symm z')) z =
      arakelovMixedWirtinger (fun p => ((arakelovBergL C σ hSmooth P A hConnected x j p : ℝ) : ℂ))
        (z, w) :=
  (arakelovMixedWirtinger_eq_dpartial_dbar hL).symm

/-- Off the pole, the kernel coefficient is holomorphic. -/
theorem arakelovBergL_mixed_differentiableAt (hJ1 : ArakelovGreenOffDiagonalContinuity C σ hSmooth P A hConnected) {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ} (hw : w ∈ N) (j : Ix) {z : ℂ} (hz : z ∈ (Φ j).target)
    (hne : (Φ j).symm z ≠ (Φ (ix x)).symm w) :
    DifferentiableAt ℂ (fun z' => arakelovMixedWirtinger
      (fun p => ((arakelovBergL C σ hSmooth P A hConnected x j p : ℝ) : ℂ)) (z', w)) z := by
  have hwt : w ∈ (Φ (ix x)).target := hR.2.1 hw
  have hG := (arakelovBergL_contDiffAt hJ1 hR hw j hz hne).of_le
    (by decide : (4 : WithTop ℕ∞) ≤ ∞)
  refine arakelovMixedWirtinger_differentiableAt_fst hG
    (c := fun z' => ((-(2 * Real.pi * A.weight j z' / VA) : ℝ) : ℂ)) ?_
  -- the open set of good pairs
  have hcW : ContinuousAt (fun p : ℂ × ℂ => ((Φ j).symm p.1, (Φ (ix x)).symm p.2)) (z, w) :=
    (((Φ j).continuousAt_symm hz).comp continuousAt_fst).prodMk
      (((Φ (ix x)).continuousAt_symm hwt).comp continuousAt_snd)
  have hne' : ∀ᶠ p in 𝓝 (z, w), (Φ j).symm p.1 ≠ (Φ (ix x)).symm p.2 :=
    hcW.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  filter_upwards [hne', prod_mem_nhds ((Φ j).open_target.mem_nhds hz)
    ((Φ (ix x)).open_target.mem_nhds hwt)] with p h1 h2
  have hfun : (fun η => ((arakelovBergL C σ hSmooth P A hConnected x j (η, p.2) : ℝ) : ℂ)) =
      fun η => ((Real.log (GA ((Φ (ix x)).symm p.2) ((Φ j).symm η)) : ℝ) : ℂ) := by
    funext η
    simp only [arakelovBergL]
    rw [complexFibreMultiplicativeGreen_reciprocity]
  rw [hfun]
  exact arakelovGreenLog_index_laplacian C σ hSmooth P A hConnected j _ h2.1 h1

/-- **The local formula in the chart `x`:** near `y ∈ N`, `y ≠ w`,
`η ∘ φ⁻¹ = 1/(2 conj (w - ·)) + ∂̄_w H(·, w)`. -/
theorem arakelovBergEta_chart_eventuallyEq {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ} (hw : w ∈ N) {y : ℂ} (hy : y ∈ N) (hyw : y ≠ w) :
    (fun z'' => arakelovBergEta C σ hSmooth P A hConnected x w ((Φ (ix x)).symm z'')) =ᶠ[𝓝 y]
      fun z'' => (2 * conj (w - z''))⁻¹ + localDbar (fun w' => ((H (z'', w') : ℝ) : ℂ)) w := by
  filter_upwards [hR.1.mem_nhds hy, isOpen_ne.mem_nhds hyw] with z'' hz'' hz''w
  have hev : (fun w' => ((Real.log (GA ((Φ (ix x)).symm z'') ((Φ (ix x)).symm w')) : ℝ) : ℂ))
      =ᶠ[𝓝 w] fun w' => ((Real.log ‖w' - z''‖ : ℝ) : ℂ) + ((H (z'', w') : ℝ) : ℂ) := by
    filter_upwards [hR.1.mem_nhds hw, isOpen_ne.mem_nhds (Ne.symm hz''w)] with w' hw' hw'z
    rw [hR.2.2.2 z'' hz'' w' hw' (Ne.symm hw'z)]
    push_cast
    ring
  have hHc : ContDiffAt ℝ ∞ (fun p => ((H p : ℝ) : ℂ)) (z'', w) :=
    arakelovGreenRegularPart_contDiffAt hR hz'' hw
  have hHd : DifferentiableAt ℝ (fun w' => ((H (z'', w') : ℝ) : ℂ)) w :=
    (hHc.comp w ((contDiff_const.prodMk contDiff_id).contDiffAt)).differentiableAt (by simp)
  have hLd : DifferentiableAt ℝ (fun w' => ((Real.log ‖w' - z''‖ : ℝ) : ℂ)) w :=
    ((Complex.ofRealCLM.contDiff.contDiffAt).comp w
      (arakelovContDiffAt_log_norm (analyticAt_id.sub analyticAt_const)
        (sub_ne_zero.mpr (Ne.symm hz''w)))).differentiableAt (by simp)
  unfold arakelovBergEta
  rw [localDbar_eq_of_eventuallyEq hev, arakelovLocalDbar_add hLd hHd,
    arakelovDbar_log_norm_sub (Ne.symm hz''w)]

theorem arakelovBergEta_chart_dpartial {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ} (hw : w ∈ N) {y : ℂ} (hy : y ∈ N) (hyw : y ≠ w) :
    DifferentiableAt ℝ (fun z'' => arakelovBergEta C σ hSmooth P A hConnected x w
      ((Φ (ix x)).symm z'')) y ∧
    localDpartial (fun z'' => arakelovBergEta C σ hSmooth P A hConnected x w
      ((Φ (ix x)).symm z'')) y = arakelovMixedWirtinger (fun p => (H p : ℂ)) (y, w) := by
  have hev := arakelovBergEta_chart_eventuallyEq hR hw hy hyw
  have hHc : ContDiffAt ℝ ∞ (fun p => ((H p : ℝ) : ℂ)) (y, w) :=
    arakelovGreenRegularPart_contDiffAt hR hy hw
  have h1 : DifferentiableAt ℝ (fun z'' : ℂ => (2 * conj (w - z''))⁻¹) y :=
    (arakelovInvConjSub_contDiffAt hyw).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun z'' => localDbar (fun w' => ((H (z'', w') : ℝ) : ℂ)) w) y :=
    (arakelovDbarSlice_contDiffAt hHc).differentiableAt (by simp)
  refine ⟨(h1.add h2).congr_of_eventuallyEq hev, ?_⟩
  rw [arakelovDpartial_eq_of_eventuallyEq hev, arakelovLocalDpartial_add h1 h2,
    arakelovDpartial_inv_conj_sub hyw, zero_add,
    ← arakelovMixedWirtinger_eq_dpartial_dbar (hHc.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞))]

/-- **Near the pole, in any chart `j`:** `∂_z (η ∘ φ_j⁻¹) = ∂_z ∂̄_w H(T ·, w) · T'`. -/
theorem arakelovBergEta_dpartial_near_pole {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ} (hw : w ∈ N) (j : Ix) {z : ℂ}
    (hzT : z ∈ ((Φ j).symm.trans (Φ (ix x))).source)
    (hTN : ((Φ j).symm.trans (Φ (ix x))) z ∈ N)
    (hne : (Φ j).symm z ≠ (Φ (ix x)).symm w) :
    DifferentiableAt ℝ (fun z' => arakelovBergEta C σ hSmooth P A hConnected x w ((Φ j).symm z')) z ∧
    localDpartial (fun z' => arakelovBergEta C σ hSmooth P A hConnected x w ((Φ j).symm z')) z =
      arakelovMixedWirtinger (fun p => (H p : ℂ)) (((Φ j).symm.trans (Φ (ix x))) z, w) *
        deriv ((Φ j).symm.trans (Φ (ix x))) z := by
  let T := (Φ j).symm.trans (Φ (ix x))
  have hTa : AnalyticAt ℂ T z :=
    (complexFibreLineFrameChart_transition_analyticOnNhd_both C₀ σ hSmooth _ j (ix x)).1 z hzT
  have hTw : T z ≠ w := by
    intro h
    apply hne
    have h1 : (Φ (ix x)).symm (T z) = (Φ j).symm z := (Φ (ix x)).left_inv hzT.2
    rw [← h1, h]
  obtain ⟨hd, hval⟩ := arakelovBergEta_chart_dpartial hR hw hTN hTw
  have hev : (fun z' => arakelovBergEta C σ hSmooth P A hConnected x w ((Φ j).symm z')) =ᶠ[𝓝 z]
      (fun z'' => arakelovBergEta C σ hSmooth P A hConnected x w ((Φ (ix x)).symm z'')) ∘ T := by
    filter_upwards [T.open_source.mem_nhds hzT] with z' hz'
    change _ = arakelovBergEta C σ hSmooth P A hConnected x w
      ((Φ (ix x)).symm ((Φ (ix x)) ((Φ j).symm z')))
    have h2 : (Φ j).symm z' ∈ (Φ (ix x)).source := hz'.2
    rw [(Φ (ix x)).left_inv h2]
  have hTd : HasDerivAt T (deriv T z) z := hTa.differentiableAt.hasDerivAt
  refine ⟨?_, ?_⟩
  · exact (hd.comp z hTd.complexToReal_fderiv.differentiableAt).congr_of_eventuallyEq hev
  · rw [arakelovDpartial_eq_of_eventuallyEq hev, arakelovDpartial_comp_of_hasDerivAt hd hTd, hval]

/-- The pole of `θ_w` lies in the source of the transition to the chart `x`. -/
theorem arakelovBerg_pole_mem {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ} (hw : w ∈ N)
    (j : Ix) {z : ℂ} (hz : z ∈ (Φ j).target) (hp : (Φ j).symm z = (Φ (ix x)).symm w) :
    z ∈ ((Φ j).symm.trans (Φ (ix x))).source ∧ ((Φ j).symm.trans (Φ (ix x))) z = w := by
  have hwt : w ∈ (Φ (ix x)).target := hR.2.1 hw
  refine ⟨⟨hz, ?_⟩, ?_⟩
  · change (Φ j).symm z ∈ (Φ (ix x)).source
    rw [hp]
    exact (Φ (ix x)).map_target hwt
  · change (Φ (ix x)) ((Φ j).symm z) = w
    rw [hp]
    exact (Φ (ix x)).right_inv hwt

/-- **The kernel coefficients are holomorphic** on every chart target. -/
theorem arakelovBergCoeff_differentiableAt (hJ1 : ArakelovGreenOffDiagonalContinuity C σ hSmooth P A hConnected) {x : Pt} {N : Set ℂ}
    {H : ℂ × ℂ → ℝ} (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ}
    (hw : w ∈ N)
    (j : Ix) {z : ℂ} (hz : z ∈ (Φ j).target) :
    DifferentiableAt ℂ (arakelovBergCoeff C σ hSmooth P A hConnected x H w j) z := by
  have hwt : w ∈ (Φ (ix x)).target := hR.2.1 hw
  by_cases hp : (Φ j).symm z = (Φ (ix x)).symm w
  · obtain ⟨hzT, hTz⟩ := arakelovBerg_pole_mem hR hw j hz hp
    let T := (Φ j).symm.trans (Φ (ix x))
    have hTa : AnalyticAt ℂ T z :=
      (complexFibreLineFrameChart_transition_analyticOnNhd_both C₀ σ hSmooth _ j (ix x)).1 z hzT
    have hTN : T z ∈ N := by rw [hTz]; exact hw
    have hTc : ContinuousAt T z := hTa.continuousAt
    have hev : arakelovBergCoeff C σ hSmooth P A hConnected x H w j =ᶠ[𝓝 z]
        fun z' => arakelovMixedWirtinger (fun p => (H p : ℂ)) (T z', w) * deriv T z' := by
      filter_upwards [T.open_source.mem_nhds hzT, hTc.preimage_mem_nhds (hR.1.mem_nhds hTN)]
        with z' h1 h2
      unfold arakelovBergCoeff
      rw [if_pos (show z' ∈ (Φ j).target from h1.1)]
      by_cases hp' : (Φ j).symm z' = (Φ (ix x)).symm w
      · rw [if_pos hp']
      · rw [if_neg hp']
        exact (arakelovBergEta_dpartial_near_pole hR hw j h1 h2 hp').2
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hk := arakelovGreenMixedKernel_differentiableAt_fst C σ hSmooth P A hConnected hR hTN hw
    exact (hk.comp z hTa.differentiableAt).mul hTa.deriv.differentiableAt
  · have hct : ContinuousAt (Φ j).symm z := (Φ j).continuousAt_symm hz
    have hev : arakelovBergCoeff C σ hSmooth P A hConnected x H w j =ᶠ[𝓝 z]
        fun z' => arakelovMixedWirtinger
          (fun p => ((arakelovBergL C σ hSmooth P A hConnected x j p : ℝ) : ℂ)) (z', w) := by
      filter_upwards [(Φ j).open_target.mem_nhds hz, hct.eventually_ne hp] with z' h1 h2
      unfold arakelovBergCoeff
      rw [if_pos h1, if_neg h2]
      exact arakelovBergEta_dpartial_eq j ((arakelovBergL_contDiffAt hJ1 hR hw j h1 h2).of_le
        (by decide : (2 : WithTop ℕ∞) ≤ ∞))
    exact (arakelovBergL_mixed_differentiableAt hJ1 hR hw j hz hp).congr_of_eventuallyEq hev

/-- **The kernel coefficients transform as a one-form.** -/
theorem arakelovBergCoeff_transition (hJ1 : ArakelovGreenOffDiagonalContinuity C σ hSmooth P A hConnected) {x : Pt} {N : Set ℂ}
    {H : ℂ × ℂ → ℝ} (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ}
    (hw : w ∈ N) (i j : Ix) {z : ℂ}
    (hz : z ∈ ((Φ i).symm.trans (Φ j)).source) :
    arakelovBergCoeff C σ hSmooth P A hConnected x H w i z =
      arakelovBergCoeff C σ hSmooth P A hConnected x H w j (((Φ i).symm.trans (Φ j)) z) *
        deriv ((Φ i).symm.trans (Φ j)) z := by
  let Tij := (Φ i).symm.trans (Φ j)
  have hzi : z ∈ (Φ i).target := hz.1
  have hzj : (Φ i).symm z ∈ (Φ j).source := hz.2
  have hTt : Tij z ∈ (Φ j).target := (Φ j).map_source hzj
  have hsy : (Φ j).symm (Tij z) = (Φ i).symm z := (Φ j).left_inv hzj
  have hTa : AnalyticAt ℂ Tij z :=
    (complexFibreLineFrameChart_transition_analyticOnNhd_both C₀ σ hSmooth _ i j).1 z hz
  have hTd : HasDerivAt Tij (deriv Tij z) z := hTa.differentiableAt.hasDerivAt
  have hcomp : ∀ᶠ z' in 𝓝 z, (Φ j).symm (Tij z') = (Φ i).symm z' := by
    filter_upwards [Tij.open_source.mem_nhds hz] with z' hz'
    exact (Φ j).left_inv hz'.2
  unfold arakelovBergCoeff
  rw [if_pos hzi, if_pos hTt, hsy]
  by_cases hp : (Φ i).symm z = (Φ (ix x)).symm w
  · rw [if_pos hp, if_pos hp]
    let Tix := (Φ i).symm.trans (Φ (ix x))
    let Tjx := (Φ j).symm.trans (Φ (ix x))
    obtain ⟨hzT, -⟩ := arakelovBerg_pole_mem hR hw i hzi hp
    have hTjs : Tij z ∈ Tjx.source := ⟨hTt, by
      change (Φ j).symm (Tij z) ∈ (Φ (ix x)).source
      rw [hsy]; exact hzT.2⟩
    have hval : Tix z = Tjx (Tij z) := by
      change (Φ (ix x)) ((Φ i).symm z) = (Φ (ix x)) ((Φ j).symm (Tij z))
      rw [hsy]
    have hev : Tix =ᶠ[𝓝 z] Tjx ∘ Tij := by
      filter_upwards [hcomp] with z' hz'
      change (Φ (ix x)) ((Φ i).symm z') = (Φ (ix x)) ((Φ j).symm (Tij z'))
      rw [hz']
    have hJa : AnalyticAt ℂ Tjx (Tij z) :=
      (complexFibreLineFrameChart_transition_analyticOnNhd_both C₀ σ hSmooth _ j (ix x)).1 _ hTjs
    have hder : deriv Tix z = deriv Tjx (Tij z) * deriv Tij z := by
      rw [hev.deriv_eq, deriv_comp z hJa.differentiableAt hTa.differentiableAt]
    change arakelovMixedWirtinger (fun p => (H p : ℂ)) (Tix z, w) * deriv Tix z =
      arakelovMixedWirtinger (fun p => (H p : ℂ)) (Tjx (Tij z), w) * deriv Tjx (Tij z) *
        deriv Tij z
    rw [hval, hder, mul_assoc]
  · rw [if_neg hp, if_neg hp]
    have hne : (Φ j).symm (Tij z) ≠ (Φ (ix x)).symm w := by rw [hsy]; exact hp
    have hLj := arakelovBergL_contDiffAt hJ1 hR hw j hTt hne
    have hd : DifferentiableAt ℝ
        (fun z' => arakelovBergEta C σ hSmooth P A hConnected x w ((Φ j).symm z')) (Tij z) :=
      (arakelovDbarSlice_contDiffAt hLj).differentiableAt (by simp)
    have hev : (fun z' => arakelovBergEta C σ hSmooth P A hConnected x w ((Φ i).symm z')) =ᶠ[𝓝 z]
        (fun z' => arakelovBergEta C σ hSmooth P A hConnected x w ((Φ j).symm z')) ∘ Tij := by
      filter_upwards [hcomp] with z' hz'
      change _ = arakelovBergEta C σ hSmooth P A hConnected x w ((Φ j).symm (Tij z'))
      rw [hz']
    rw [arakelovDpartial_eq_of_eventuallyEq hev, arakelovDpartial_comp_of_hasDerivAt hd hTd]

/-- **`θ_w` as an actual holomorphic one-form.** -/
def arakelovBergmanKernelForm (hJ1 : ArakelovGreenOffDiagonalContinuity C σ hSmooth P A hConnected) {x : Pt} {N : Set ℂ}
    {H : ℂ × ℂ → ℝ} (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ}
    (hw : w ∈ N) :
    ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P :=
  (⟨fun j z => arakelovBergCoeff C σ hSmooth P A hConnected x H w j z,
    ⟨fun j => DifferentiableOn.analyticOnNhd
        (fun z hz => (arakelovBergCoeff_differentiableAt hJ1 hR hw j hz).differentiableWithinAt)
        (Φ j).open_target,
      fun i j z hz => arakelovBergCoeff_transition hJ1 hR hw i j hz,
      fun j z hz => by
        change arakelovBergCoeff C σ hSmooth P A hConnected x H w j z = 0
        unfold arakelovBergCoeff
        rw [if_neg hz]⟩⟩ : ComplexFibreUnitCorrectedHolomorphicOneForms C₀ σ hSmooth)

/-- **Its chart-`x` coefficient on `N` is `∂_z ∂̄_w H(·, w)`.** -/
theorem arakelovBergmanKernelForm_val_chart (hJ1 : ArakelovGreenOffDiagonalContinuity C σ hSmooth P A hConnected) {x : Pt} {N : Set ℂ}
    {H : ℂ × ℂ → ℝ} (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ}
    (hw : w ∈ N) {z : ℂ} (hz : z ∈ N) :
    (arakelovBergmanKernelForm hJ1 hR hw).val (ix x) z =
      arakelovMixedWirtinger (fun p => (H p : ℂ)) (z, w) := by
  have hzt : z ∈ (Φ (ix x)).target := hR.2.1 hz
  change arakelovBergCoeff C σ hSmooth P A hConnected x H w (ix x) z = _
  unfold arakelovBergCoeff
  rw [if_pos hzt]
  by_cases hp : (Φ (ix x)).symm z = (Φ (ix x)).symm w
  · rw [if_pos hp]
    have hzw : z = w := (Φ (ix x)).symm.injOn hzt (hR.2.1 hw) hp
    let T := (Φ (ix x)).symm.trans (Φ (ix x))
    have hzT : z ∈ T.source := ⟨hzt, (Φ (ix x)).map_target hzt⟩
    have hTz : T z = z := (Φ (ix x)).right_inv hzt
    have hev : T =ᶠ[𝓝 z] id := by
      filter_upwards [(Φ (ix x)).open_target.mem_nhds hzt] with z' hz'
      exact (Φ (ix x)).right_inv hz'
    change arakelovMixedWirtinger (fun p => (H p : ℂ)) (T z, w) * deriv T z = _
    rw [hTz, hev.deriv_eq, deriv_id, mul_one]
  · rw [if_neg hp]
    have hzw : z ≠ w := fun h => hp (by rw [h])
    exact (arakelovBergEta_chart_dpartial hR hw hz hzw).2

end Kernel

end ArithCoh.Faltings.RiemannRochConstruction
