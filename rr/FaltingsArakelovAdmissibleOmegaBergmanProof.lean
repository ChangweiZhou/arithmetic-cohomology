import FaltingsArakelovAdmissibleOmegaBergmanKernel
import FaltingsArakelovAdmissibleOmegaBergmanStokes
import RequestProject.Archimedean.ComplexFibreAnalyticRRLocal
import RequestProject.Archimedean.ComplexFibreSupportedDensityPartition

/-! # MBerg step (4b): the Bergman pairing `⟪ω, θ_w⟫ = (π/2) conj ω(w)`, and the identity

With `θ_w` from rr/FaltingsArakelovAdmissibleOmegaBergmanKernel.lean:
* off a small disc around `w`, `θ_w = ∂ η` with `η = ∂̄_w log G`; near `w`,
  `η = 1/(2 conj (w - z)) + ∂̄_w H(z, w)` in the chart `x`;
* with a cutoff `χ = 1` near `w`, `F = η - χ/(2 conj (w - ·))` is a global smooth function and
  `θ_w = ∂F + ζ` with `ζ = ∂χ/(2 conj (w - ·))` supported in the chart `x` (hole-cut Stokes);
* `⟪ω, ∂F⟫ = 0` (global Stokes, rr/FaltingsArakelovAdmissibleOmegaBergmanStokes.lean), and the
  `ζ` term collapses to one chart integral, which Cauchy–Pompeiu
  (`complexFibreRR_cauchyPompeiu`) evaluates to `(π/2) conj ω(w)`.

Hence `ArakelovGreenMixedKernelRepresentation`, and so `ArakelovGreenBergmanIdentity`, follow from
the off-diagonal continuity part of `ArakelovGreenJointRegularity` (MJR).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped Topology Classical ContDiff ComplexConjugate InnerProductSpace
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- A smooth cutoff, `1` near `w`, compactly supported inside `N`. -/
structure ArakelovBergCutoff (N : Set ℂ) (w : ℂ) where
  χ : ℂ → ℝ
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  sub : tsupport χ ⊆ N
  one : ∀ᶠ z in 𝓝 w, χ z = 1

theorem arakelovBergCutoff_exists {N : Set ℂ} (hN : IsOpen N) {w : ℂ} (hw : w ∈ N) :
    Nonempty (ArakelovBergCutoff N w) := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hN w hw
  let f : ContDiffBump w := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨⟨fun z => f z, f.contDiff, f.hasCompactSupport, ?_, ?_⟩⟩
  · rw [f.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show ε / 2 < ε by linarith)).trans hb
  · filter_upwards [Metric.ball_mem_nhds w (by positivity : (0 : ℝ) < ε / 4)] with z hz
    exact f.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)

theorem ArakelovBergCutoff.mem_tsupport {N : Set ℂ} {w : ℂ} (c : ArakelovBergCutoff N w) :
    w ∈ tsupport c.χ :=
  subset_tsupport _ (by rw [Function.mem_support, c.one.self_of_nhds]; exact one_ne_zero)

theorem ArakelovBergCutoff.eventually_zero {N : Set ℂ} {w : ℂ} (c : ArakelovBergCutoff N w)
    {z : ℂ} (hz : z ∉ tsupport c.χ) : ∀ᶠ y in 𝓝 z, c.χ y = 0 :=
  Filter.mem_of_superset ((isClosed_tsupport c.χ).isOpen_compl.mem_nhds hz) fun y hy =>
    image_eq_zero_of_notMem_tsupport hy

/-- `s₀(z) = 1 / (2 conj (w - z))`. -/
def arakelovBergS0 (w z : ℂ) : ℂ := (2 * conj (w - z))⁻¹

/-- `(1 - χ) s₀` is smooth everywhere (it vanishes near `w`). -/
theorem arakelovBergCutS0_contDiffAt {N : Set ℂ} {w : ℂ} (c : ArakelovBergCutoff N w) (y : ℂ) :
    ContDiffAt ℝ ∞ (fun z => (1 - (c.χ z : ℂ)) * arakelovBergS0 w z) y := by
  by_cases hy : y = w
  · subst hy
    refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [c.one] with z hz
    rw [hz]
    simp
  · exact (contDiffAt_const.sub ((Complex.ofRealCLM.contDiff.comp c.smooth).contDiffAt)).mul
      (arakelovInvConjSub_contDiffAt hy)

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance arakelovOmegaBPPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance arakelovOmegaBPPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
local instance arakelovOmegaBPPointT2 :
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

/-- The chart-`x` formula for `F` near `w`. -/
def arakelovBergFloc (H : ℂ × ℂ → ℝ) (w : ℂ) (χ : ℂ → ℝ) (y : ℂ) : ℂ :=
  localDbar (fun w' => ((H (y, w') : ℝ) : ℂ)) w + (1 - (χ y : ℂ)) * arakelovBergS0 w y

/-- The global smooth function `F = η - χ s₀`. -/
def arakelovBergF (x : Pt) (N : Set ℂ) (H : ℂ × ℂ → ℝ) (w : ℂ) (χ : ℂ → ℝ) (p : Pt) : ℂ :=
  if p ∈ (Φ (ix x)).source ∧ (Φ (ix x)) p ∈ N then arakelovBergFloc H w χ ((Φ (ix x)) p)
  else arakelovBergEta C σ hSmooth P A hConnected x w p

variable {C σ hSmooth P A hConnected}

theorem arakelovBergFloc_contDiffAt {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ} (hw : w ∈ N)
    (c : ArakelovBergCutoff N w) {y : ℂ} (hy : y ∈ N) :
    ContDiffAt ℝ ∞ (arakelovBergFloc H w c.χ) y :=
  (arakelovDbarSlice_contDiffAt (arakelovGreenRegularPart_contDiffAt hR hy hw)).add
    (arakelovBergCutS0_contDiffAt c y)

theorem arakelovBergFloc_eq {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ} (hw : w ∈ N)
    (c : ArakelovBergCutoff N w) {y : ℂ} (hy : y ∈ N) (hyw : y ≠ w) :
    arakelovBergFloc H w c.χ y =
      arakelovBergEta C σ hSmooth P A hConnected x w ((Φ (ix x)).symm y) -
        (c.χ y : ℂ) * arakelovBergS0 w y := by
  have h : arakelovBergEta C σ hSmooth P A hConnected x w ((Φ (ix x)).symm y) =
      (2 * conj (w - y))⁻¹ + localDbar (fun w' => ((H (y, w') : ℝ) : ℂ)) w :=
    (arakelovBergEta_chart_eventuallyEq hR hw hy hyw).self_of_nhds
  rw [h]
  unfold arakelovBergFloc arakelovBergS0
  ring

/-- Outside the compact `φ⁻¹ (supp χ)`, `F = η`. -/
theorem arakelovBergF_eq_eta {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ} (hw : w ∈ N)
    (c : ArakelovBergCutoff N w) {p : Pt}
    (hp : p ∉ (Φ (ix x)).symm '' tsupport c.χ) :
    arakelovBergF C σ hSmooth P A hConnected x N H w c.χ p =
      arakelovBergEta C σ hSmooth P A hConnected x w p := by
  unfold arakelovBergF
  split_ifs with hreg
  · have hnot : (Φ (ix x)) p ∉ tsupport c.χ := fun h =>
      hp ⟨_, h, (Φ (ix x)).left_inv hreg.1⟩
    have hχ0 : c.χ ((Φ (ix x)) p) = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hne : (Φ (ix x)) p ≠ w := fun h => hnot (h ▸ c.mem_tsupport)
    rw [arakelovBergFloc_eq hR hw c hreg.2 hne, (Φ (ix x)).left_inv hreg.1, hχ0]
    simp
  · rfl

theorem arakelovBergKp_isClosed {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ}
    (c : ArakelovBergCutoff N w) : IsClosed ((Φ (ix x)).symm '' tsupport c.χ) :=
  (c.compact.image_of_continuousOn ((Φ (ix x)).continuousOn_symm.mono
    (c.sub.trans hR.2.1))).isClosed

/-- **`F` is smooth in every frame chart.** -/
theorem arakelovBergF_chart_contDiffAt
    (hJ1 : ArakelovGreenOffDiagonalContinuity C σ hSmooth P A hConnected) {x : Pt} {N : Set ℂ}
    {H : ℂ × ℂ → ℝ} (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ}
    (hw : w ∈ N) (c : ArakelovBergCutoff N w) (j : Ix) {z : ℂ} (hz : z ∈ (Φ j).target) :
    ContDiffAt ℝ ∞ (fun z' => arakelovBergF C σ hSmooth P A hConnected x N H w c.χ
      ((Φ j).symm z')) z := by
  let φ := Φ (ix x)
  by_cases hK : (Φ j).symm z ∈ φ.symm '' tsupport c.χ
  · obtain ⟨k, hk, hkz⟩ := hK
    have hkN : k ∈ N := c.sub hk
    have hkt : k ∈ φ.target := hR.2.1 hkN
    have hps : (Φ j).symm z ∈ φ.source := by rw [← hkz]; exact φ.map_target hkt
    let T := (Φ j).symm.trans φ
    have hzT : z ∈ T.source := ⟨hz, hps⟩
    have hTz : T z = k := by
      change φ ((Φ j).symm z) = k
      rw [← hkz, φ.right_inv hkt]
    have hTa : AnalyticAt ℂ T z :=
      (complexFibreLineFrameChart_transition_analyticOnNhd_both C₀ σ hSmooth _ j (ix x)).1 z hzT
    have hTr : ContDiffAt ℝ ∞ T z := (hTa.contDiffAt (n := ∞)).restrict_scalars ℝ
    have hFl : ContDiffAt ℝ ∞ (arakelovBergFloc H w c.χ) (T z) := by
      rw [hTz]; exact arakelovBergFloc_contDiffAt hR hw c hkN
    have hTN : ∀ᶠ z' in 𝓝 z, T z' ∈ N :=
      hTa.continuousAt.preimage_mem_nhds (by rw [hTz]; exact hR.1.mem_nhds hkN)
    refine (hFl.comp z hTr).congr_of_eventuallyEq ?_
    filter_upwards [T.open_source.mem_nhds hzT, hTN] with z' h1 h2
    have h1' : (Φ j).symm z' ∈ φ.source := h1.2
    change arakelovBergF C σ hSmooth P A hConnected x N H w c.χ ((Φ j).symm z') =
      arakelovBergFloc H w c.χ (φ ((Φ j).symm z'))
    unfold arakelovBergF
    rw [if_pos ⟨h1', h2⟩]
  · have hne : (Φ j).symm z ≠ φ.symm w := fun h => hK ⟨w, c.mem_tsupport, h.symm⟩
    have hL := arakelovBergL_contDiffAt hJ1 hR hw j hz hne
    have hη : ContDiffAt ℝ ∞ (fun z' => arakelovBergEta C σ hSmooth P A hConnected x w
        ((Φ j).symm z')) z :=
      arakelovDbarSlice_contDiffAt hL
    refine hη.congr_of_eventuallyEq ?_
    have hct : ContinuousAt (Φ j).symm z := (Φ j).continuousAt_symm hz
    filter_upwards [hct.preimage_mem_nhds ((arakelovBergKp_isClosed hR c).isOpen_compl.mem_nhds hK)]
      with z' hz'
    exact arakelovBergF_eq_eta hR hw c hz'

/-! ### The decomposition `θ_w = ∂F + ζ` -/

/-- The smooth global scalar `conj F`. -/
def arakelovBergS (hJ1 : ArakelovGreenOffDiagonalContinuity C σ hSmooth P A hConnected) {x : Pt} {N : Set ℂ}
    {H : ℂ × ℂ → ℝ} (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ}
    (hw : w ∈ N) (c : ArakelovBergCutoff N w) : complexFibreSmoothScalarSubmodule C₀ σ hSmooth :=
  arakelovSmoothScalarOfCharts C₀ σ hSmooth
    (fun p => star (arakelovBergF C σ hSmooth P A hConnected x N H w c.χ p))
    (fun j z hz => ((Complex.conjCLE.contDiff.contDiffAt).comp z
      (arakelovBergF_chart_contDiffAt hJ1 hR hw c j hz)).contDiffWithinAt)

/-- The remainder density `conj om · (θ - ∂F)` in a chart. -/
def arakelovBergE (θ om : ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P)
    (Fp : Pt → ℂ) (j : Ix) (z : ℂ) : ℂ :=
  if z ∈ (Φ j).target then
    conj (om.val j z) * (θ.val j z - localDpartial (fun z' => Fp ((Φ j).symm z')) z)
  else 0

/-- **Pointwise decomposition of the Bergman pairing density.** -/
theorem arakelovBerg_density_eq (hJ1 : ArakelovGreenOffDiagonalContinuity C σ hSmooth P A hConnected) {x : Pt} {N : Set ℂ}
    {H : ℂ × ℂ → ℝ} (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ}
    (hw : w ∈ N) (c : ArakelovBergCutoff N w) (om : ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P)
    (i : P.frames) (z : ℂ) :
    complexFibreSupportedHolomorphicOneFormPairingDensity C₀ σ hSmooth P om
        (arakelovBergmanKernelForm hJ1 hR hw) i z =
      complexFibreSupportedScalarFormPairingDensity C₀ σ hSmooth P
          (complexFibreGlobalScalarDbar C₀ σ hSmooth (arakelovBergS hJ1 hR hw c))
          (complexFibreHolomorphicOneFormConjugate C₀ σ hSmooth om) i z +
        (complexFibrePartitionChartWeight C₀ σ hSmooth _ P i z : ℂ) *
          arakelovBergE (arakelovBergmanKernelForm hJ1 hR hw) om
            (arakelovBergF C σ hSmooth P A hConnected x N H w c.χ) i.val z := by
  unfold complexFibreSupportedHolomorphicOneFormPairingDensity
    complexFibreSupportedScalarFormPairingDensity arakelovBergE
  rw [complexFibreHolomorphicOneFormConjugate_coefficient]
  by_cases hz : z ∈ (Φ i.val).target
  · rw [if_pos hz, complexFibreOriginalScalarFormCoefficient_dbar C₀ σ hSmooth _ i.val z hz]
    have hFd : DifferentiableAt ℝ (fun z' => arakelovBergF C σ hSmooth P A hConnected x N H w c.χ
        ((Φ i.val).symm z')) z :=
      (arakelovBergF_chart_contDiffAt hJ1 hR hw c i.val hz).differentiableAt (by simp)
    have hchart : complexFibreScalarInChart C₀ σ hSmooth (arakelovBergS hJ1 hR hw c).val i.val.center =
        fun z' => star (arakelovBergF C σ hSmooth P A hConnected x N H w c.χ ((Φ i.val).symm z')) :=
      rfl
    rw [hchart, ← localDpartial_eq_star_localDbar_star hFd]
    ring
  · rw [if_neg hz]
    have h1 : complexFibreOriginalScalarFormCoefficient C₀ σ hSmooth
        (complexFibreGlobalScalarDbar C₀ σ hSmooth (arakelovBergS hJ1 hR hw c)) i.val z = 0 := by
      unfold complexFibreOriginalScalarFormCoefficient
      rw [dif_neg hz]
    have h2 : (arakelovBergmanKernelForm hJ1 hR hw).val i.val z = 0 :=
      (arakelovBergmanKernelForm hJ1 hR hw).property.2.2 i.val z hz
    rw [h1, h2]
    simp

/-- Away from `φ⁻¹ (supp χ)` the remainder vanishes. -/
theorem arakelovBergE_eq_zero (hJ1 : ArakelovGreenOffDiagonalContinuity C σ hSmooth P A hConnected) {x : Pt} {N : Set ℂ}
    {H : ℂ × ℂ → ℝ} (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ}
    (hw : w ∈ N) (c : ArakelovBergCutoff N w) (om : ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P)
    (j : Ix) {z : ℂ} (hz : z ∈ (Φ j).target)
    (hK : (Φ j).symm z ∉ (Φ (ix x)).symm '' tsupport c.χ) :
    arakelovBergE (arakelovBergmanKernelForm hJ1 hR hw) om
      (arakelovBergF C σ hSmooth P A hConnected x N H w c.χ) j z = 0 := by
  unfold arakelovBergE
  rw [if_pos hz]
  have hne : (Φ j).symm z ≠ (Φ (ix x)).symm w := fun h => hK ⟨w, c.mem_tsupport, h.symm⟩
  have hct : ContinuousAt (Φ j).symm z := (Φ j).continuousAt_symm hz
  have hev : (fun z' => arakelovBergF C σ hSmooth P A hConnected x N H w c.χ ((Φ j).symm z')) =ᶠ[𝓝 z]
      fun z' => arakelovBergEta C σ hSmooth P A hConnected x w ((Φ j).symm z') := by
    filter_upwards [hct.preimage_mem_nhds ((arakelovBergKp_isClosed hR c).isOpen_compl.mem_nhds hK)]
      with z' hz'
    exact arakelovBergF_eq_eta hR hw c hz'
  have hθ : (arakelovBergmanKernelForm hJ1 hR hw).val j z =
      localDpartial (fun z' => arakelovBergEta C σ hSmooth P A hConnected x w ((Φ j).symm z')) z := by
    change arakelovBergCoeff C σ hSmooth P A hConnected x H w j z = _
    unfold arakelovBergCoeff
    rw [if_pos hz, if_neg hne]
  rw [hθ, arakelovDpartial_eq_of_eventuallyEq hev, sub_self, mul_zero]

/-- The remainder transforms as a density. -/
theorem arakelovBergE_transport (hJ1 : ArakelovGreenOffDiagonalContinuity C σ hSmooth P A hConnected) {x : Pt} {N : Set ℂ}
    {H : ℂ × ℂ → ℝ} (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ}
    (hw : w ∈ N) (c : ArakelovBergCutoff N w) (om : ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P)
    (i : Ix) {z : ℂ} (hz : z ∈ ((Φ i).symm.trans (Φ (ix x))).source) :
    arakelovBergE (arakelovBergmanKernelForm hJ1 hR hw) om
        (arakelovBergF C σ hSmooth P A hConnected x N H w c.χ) i z =
      (Complex.normSq (deriv ((Φ i).symm.trans (Φ (ix x))) z) : ℂ) *
        arakelovBergE (arakelovBergmanKernelForm hJ1 hR hw) om
          (arakelovBergF C σ hSmooth P A hConnected x N H w c.χ) (ix x)
          (((Φ i).symm.trans (Φ (ix x))) z) := by
  let T := (Φ i).symm.trans (Φ (ix x))
  let θ := arakelovBergmanKernelForm hJ1 hR hw
  let Fp := arakelovBergF C σ hSmooth P A hConnected x N H w c.χ
  have hzi : z ∈ (Φ i).target := hz.1
  have hTt : T z ∈ (Φ (ix x)).target := (Φ (ix x)).map_source hz.2
  have hTa : AnalyticAt ℂ T z :=
    (complexFibreLineFrameChart_transition_analyticOnNhd_both C₀ σ hSmooth _ i (ix x)).1 z hz
  have hTd : HasDerivAt T (deriv T z) z := hTa.differentiableAt.hasDerivAt
  have hθt := θ.property.2.1 i (ix x) z hz
  have homt := om.property.2.1 i (ix x) z hz
  have hFd : DifferentiableAt ℝ (fun z' => Fp ((Φ (ix x)).symm z')) (T z) :=
    (arakelovBergF_chart_contDiffAt hJ1 hR hw c (ix x) hTt).differentiableAt (by simp)
  have hev : (fun z' => Fp ((Φ i).symm z')) =ᶠ[𝓝 z]
      (fun z' => Fp ((Φ (ix x)).symm z')) ∘ T := by
    filter_upwards [T.open_source.mem_nhds hz] with z' hz'
    have h2 : (Φ i).symm z' ∈ (Φ (ix x)).source := hz'.2
    change Fp ((Φ i).symm z') = Fp ((Φ (ix x)).symm ((Φ (ix x)) ((Φ i).symm z')))
    rw [(Φ (ix x)).left_inv h2]
  have hdF : localDpartial (fun z' => Fp ((Φ i).symm z')) z =
      localDpartial (fun z' => Fp ((Φ (ix x)).symm z')) (T z) * deriv T z := by
    rw [arakelovDpartial_eq_of_eventuallyEq hev, arakelovDpartial_comp_of_hasDerivAt hFd hTd]
  unfold arakelovBergE
  rw [if_pos hzi, if_pos hTt]
  change conj (om.val i z) * (θ.val i z - localDpartial (fun z' => Fp ((Φ i).symm z')) z) =
    (Complex.normSq (deriv T z) : ℂ) * (conj (om.val (ix x) (T z)) *
      (θ.val (ix x) (T z) - localDpartial (fun z' => Fp ((Φ (ix x)).symm z')) (T z)))
  rw [hdF]
  change conj (om.val i z) * (θ.val i z - _) = _
  rw [hθt, homt, Complex.normSq_eq_conj_mul_self, map_mul]
  ring

/-- The remainder density is integrable. -/
theorem arakelovBergE_integrable (hJ1 : ArakelovGreenOffDiagonalContinuity C σ hSmooth P A hConnected) {x : Pt} {N : Set ℂ}
    {H : ℂ × ℂ → ℝ} (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ}
    (hw : w ∈ N) (c : ArakelovBergCutoff N w) (om : ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P)
    (i : P.frames) :
    Integrable (fun z : ℂ => (complexFibrePartitionChartWeight C₀ σ hSmooth _ P i z : ℂ) *
      arakelovBergE (arakelovBergmanKernelForm hJ1 hR hw) om
        (arakelovBergF C σ hSmooth P A hConnected x N H w c.χ) i.val z) := by
  have h1 := complexFibreSupportedHolomorphicOneFormPairingDensity_integrable C₀ σ hSmooth P om
    (arakelovBergmanKernelForm hJ1 hR hw) i
  have h2 := complexFibreSupportedScalarFormPairingDensity_integrable C₀ σ hSmooth P
    (complexFibreGlobalScalarDbar C₀ σ hSmooth (arakelovBergS hJ1 hR hw c))
    (complexFibreHolomorphicOneFormConjugate C₀ σ hSmooth om) i
  refine (h1.sub h2).congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply]
  rw [arakelovBerg_density_eq hJ1 hR hw c om i z]
  ring

/-! ### The chart-`x` remainder and Cauchy–Pompeiu -/

theorem ArakelovBergCutoff.dpartial_eq_zero {N : Set ℂ} {w : ℂ} (c : ArakelovBergCutoff N w)
    {z : ℂ} (hz : z ∉ tsupport c.χ) :
    localDpartial (fun y => ((c.χ y : ℝ) : ℂ)) z = 0 ∧ localDbar (fun y => ((c.χ y : ℝ) : ℂ)) z = 0 := by
  have hev : (fun y => ((c.χ y : ℝ) : ℂ)) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
    filter_upwards [c.eventually_zero hz] with y hy
    rw [hy, Complex.ofReal_zero]
  refine ⟨?_, ?_⟩
  · rw [arakelovDpartial_eq_of_eventuallyEq hev]
    simp [localDpartial]
  · rw [localDbar_eq_of_eventuallyEq hev]
    simp [localDbar]

theorem ArakelovBergCutoff.dpartial_at_center {N : Set ℂ} {w : ℂ} (c : ArakelovBergCutoff N w) :
    localDpartial (fun y => ((c.χ y : ℝ) : ℂ)) w = 0 := by
  have hev : (fun y => ((c.χ y : ℝ) : ℂ)) =ᶠ[𝓝 w] fun _ => (1 : ℂ) := by
    filter_upwards [c.one] with y hy
    rw [hy, Complex.ofReal_one]
  rw [arakelovDpartial_eq_of_eventuallyEq hev]
  simp [localDpartial]

theorem ArakelovBergCutoff.dpartial_eq_star_dbar {N : Set ℂ} {w : ℂ} (c : ArakelovBergCutoff N w)
    (z : ℂ) : localDpartial (fun y => ((c.χ y : ℝ) : ℂ)) z =
      star (localDbar (fun y => ((c.χ y : ℝ) : ℂ)) z) := by
  have hd : DifferentiableAt ℝ (fun y => ((c.χ y : ℝ) : ℂ)) z :=
    ((Complex.ofRealCLM.contDiff.comp c.smooth).differentiable (by simp)) z
  rw [localDpartial_eq_star_localDbar_star hd]
  congr 2
  funext y
  exact Complex.conj_ofReal _

/-- `∂(1 - χ) s₀ = -∂χ · s₀`. -/
theorem arakelovBergCutS0_dpartial {N : Set ℂ} {w : ℂ} (c : ArakelovBergCutoff N w) (z : ℂ) :
    localDpartial (fun y => (1 - (c.χ y : ℂ)) * arakelovBergS0 w y) z =
      -(localDpartial (fun y => ((c.χ y : ℝ) : ℂ)) z * arakelovBergS0 w z) := by
  by_cases hz : z = w
  · subst hz
    have hev : (fun y => (1 - (c.χ y : ℂ)) * arakelovBergS0 z y) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
      filter_upwards [c.one] with y hy
      rw [hy]
      simp
    rw [arakelovDpartial_eq_of_eventuallyEq hev, c.dpartial_at_center]
    simp [localDpartial]
  · have hχd : DifferentiableAt ℝ (fun y => ((c.χ y : ℝ) : ℂ)) z :=
      ((Complex.ofRealCLM.contDiff.comp c.smooth).differentiable (by simp)) z
    have h1 : DifferentiableAt ℝ (fun y => 1 - (c.χ y : ℂ)) z := (differentiableAt_const _).sub hχd
    have h2 : DifferentiableAt ℝ (arakelovBergS0 w) z :=
      (arakelovInvConjSub_contDiffAt hz).differentiableAt (by simp)
    rw [localDpartial_mul h1 h2]
    have h3 : localDpartial (arakelovBergS0 w) z = 0 := arakelovDpartial_inv_conj_sub hz
    have h4 : localDpartial (fun y => 1 - (c.χ y : ℂ)) z =
        -localDpartial (fun y => ((c.χ y : ℝ) : ℂ)) z := by
      unfold localDpartial
      rw [fderiv_const_sub]
      simp only [ContinuousLinearMap.neg_apply]
      ring
    rw [h3, h4]
    ring

/-- `ψ = χ · ω_x` (extended by zero). -/
def arakelovBergPsi {N : Set ℂ} {w : ℂ} (c : ArakelovBergCutoff N w)
    (om : ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P) (x : Pt) (z : ℂ) : ℂ :=
  (c.χ z : ℂ) * om.val (ix x) z

theorem arakelovBergPsi_eventually_zero {N : Set ℂ} {w : ℂ} (c : ArakelovBergCutoff N w)
    (om : ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P) (x : Pt) {z : ℂ}
    (hz : z ∉ tsupport c.χ) : arakelovBergPsi c om x =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
  filter_upwards [c.eventually_zero hz] with y hy
  simp [arakelovBergPsi, hy]

theorem arakelovBergPsi_contDiff {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ}
    (c : ArakelovBergCutoff N w) (om : ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P) :
    ContDiff ℝ ∞ (arakelovBergPsi c om x) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z ∈ tsupport c.χ
  · have hzt : z ∈ (Φ (ix x)).target := hR.2.1 (c.sub hz)
    have hωa : AnalyticAt ℂ (om.val (ix x)) z := om.property.1 (ix x) z hzt
    exact ((Complex.ofRealCLM.contDiff.comp c.smooth).contDiffAt).mul
      ((hωa.contDiffAt (n := ∞)).restrict_scalars ℝ)
  · exact contDiffAt_const.congr_of_eventuallyEq (arakelovBergPsi_eventually_zero c om x hz)

theorem arakelovBergPsi_hasCompactSupport {N : Set ℂ} {w : ℂ} (c : ArakelovBergCutoff N w)
    (om : ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P) (x : Pt) :
    HasCompactSupport (arakelovBergPsi c om x) := by
  refine HasCompactSupport.intro c.compact fun z hz => ?_
  simp [arakelovBergPsi, image_eq_zero_of_notMem_tsupport hz]

/-- **The chart-`x` remainder is a Cauchy–Pompeiu integrand.** -/
theorem arakelovBergE_chart_eq (hJ1 : ArakelovGreenOffDiagonalContinuity C σ hSmooth P A hConnected) {x : Pt} {N : Set ℂ}
    {H : ℂ × ℂ → ℝ} (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ}
    (hw : w ∈ N) (c : ArakelovBergCutoff N w) (om : ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P)
    (z : ℂ) :
    arakelovBergE (arakelovBergmanKernelForm hJ1 hR hw) om
        (arakelovBergF C σ hSmooth P A hConnected x N H w c.χ) (ix x) z =
      conj (-(1 / 2 : ℂ) * ((z - w)⁻¹ * localDbar (arakelovBergPsi c om x) z)) := by
  by_cases hzN : z ∈ N
  · have hzt : z ∈ (Φ (ix x)).target := hR.2.1 hzN
    have hθ := arakelovBergmanKernelForm_val_chart hJ1 hR hw hzN
    have hFev : (fun z' => arakelovBergF C σ hSmooth P A hConnected x N H w c.χ
        ((Φ (ix x)).symm z')) =ᶠ[𝓝 z] arakelovBergFloc H w c.χ := by
      filter_upwards [hR.1.mem_nhds hzN] with z' hz'
      have hz't : z' ∈ (Φ (ix x)).target := hR.2.1 hz'
      unfold arakelovBergF
      rw [(Φ (ix x)).right_inv hz't, if_pos ⟨(Φ (ix x)).map_target hz't, by
        rw [(Φ (ix x)).right_inv hz't]; exact hz'⟩]
    have hHc := arakelovGreenRegularPart_contDiffAt hR hzN hw
    have hsl : DifferentiableAt ℝ (fun y => localDbar (fun w' => ((H (y, w') : ℝ) : ℂ)) w) z :=
      (arakelovDbarSlice_contDiffAt hHc).differentiableAt (by simp)
    have hg : DifferentiableAt ℝ (fun y => (1 - (c.χ y : ℂ)) * arakelovBergS0 w y) z :=
      (arakelovBergCutS0_contDiffAt c z).differentiableAt (by simp)
    have hFl : localDpartial (arakelovBergFloc H w c.χ) z =
        arakelovMixedWirtinger (fun p => (H p : ℂ)) (z, w) -
          localDpartial (fun y => ((c.χ y : ℝ) : ℂ)) z * arakelovBergS0 w z := by
      unfold arakelovBergFloc
      rw [arakelovLocalDpartial_add hsl hg, arakelovBergCutS0_dpartial c z,
        ← arakelovMixedWirtinger_eq_dpartial_dbar (hHc.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞))]
      ring
    have hωa : AnalyticAt ℂ (om.val (ix x)) z := om.property.1 (ix x) z hzt
    have hχd : DifferentiableAt ℝ (fun y => ((c.χ y : ℝ) : ℂ)) z :=
      ((Complex.ofRealCLM.contDiff.comp c.smooth).differentiable (by simp)) z
    have hψ : localDbar (arakelovBergPsi c om x) z =
        localDbar (fun y => ((c.χ y : ℝ) : ℂ)) z * om.val (ix x) z := by
      unfold arakelovBergPsi
      rw [localDbar_mul hχd hωa.differentiableAt.restrictScalars ℝ,
        localDbar_of_hasDerivAt hωa.differentiableAt.hasDerivAt, mul_zero, add_zero]
    unfold arakelovBergE
    rw [if_pos hzt, hθ, arakelovDpartial_eq_of_eventuallyEq hFev, hFl, hψ,
      c.dpartial_eq_star_dbar z]
    have hs0 : arakelovBergS0 w z = -(1 / 2 : ℂ) * (conj (z - w))⁻¹ := by
      unfold arakelovBergS0
      rw [show w - z = -(z - w) by ring, map_neg, mul_neg, inv_neg, mul_inv]
      ring
    rw [hs0]
    simp only [map_mul, map_neg, map_inv₀, map_div₀, map_one, map_ofNat, Complex.star_def]
    ring
  · have hzK : z ∉ tsupport c.χ := fun h => hzN (c.sub h)
    have hψ0 : localDbar (arakelovBergPsi c om x) z = 0 := by
      rw [localDbar_eq_of_eventuallyEq (arakelovBergPsi_eventually_zero c om x hzK)]
      simp [localDbar]
    rw [hψ0, mul_zero, mul_zero, map_zero]
    by_cases hzt : z ∈ (Φ (ix x)).target
    · refine arakelovBergE_eq_zero hJ1 hR hw c om (ix x) hzt ?_
      rintro ⟨k, hk, hkz⟩
      have hkt : k ∈ (Φ (ix x)).target := hR.2.1 (c.sub hk)
      exact hzK ((Φ (ix x)).symm.injOn hkt hzt hkz ▸ hk)
    · unfold arakelovBergE
      rw [if_neg hzt]

/-- **`⟪ω, θ_w⟫ = (π/2) conj ω(w)`.** -/
theorem arakelovBergmanKernelForm_inner
    (hJ1 : ArakelovGreenOffDiagonalContinuity C σ hSmooth P A hConnected) {x : Pt} {N : Set ℂ}
    {H : ℂ × ℂ → ℝ} (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {w : ℂ}
    (hw : w ∈ N) (om : ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P) :
    ⟪om, arakelovBergmanKernelForm hJ1 hR hw⟫_ℂ =
      ((Real.pi / 2 : ℝ) : ℂ) * star (om.val (ix x) w) := by
  obtain ⟨c⟩ := arakelovBergCutoff_exists hR.1 hw
  let E := arakelovBergE (arakelovBergmanKernelForm hJ1 hR hw) om
    (arakelovBergF C σ hSmooth P A hConnected x N H w c.χ)
  rw [complexFibreHolomorphicOneFormEnergySection_inner]
  unfold complexFibreHolomorphicOneFormPairing
  have hsplit : ∀ i : P.frames, (∫ z, complexFibreSupportedHolomorphicOneFormPairingDensity C₀ σ
      hSmooth P om (arakelovBergmanKernelForm hJ1 hR hw) i z) =
      (∫ z, complexFibreSupportedScalarFormPairingDensity C₀ σ hSmooth P
          (complexFibreGlobalScalarDbar C₀ σ hSmooth (arakelovBergS hJ1 hR hw c))
          (complexFibreHolomorphicOneFormConjugate C₀ σ hSmooth om) i z) +
        ∫ z, (complexFibrePartitionChartWeight C₀ σ hSmooth _ P i z : ℂ) * E i.val z := by
    intro i
    rw [← integral_add (complexFibreSupportedScalarFormPairingDensity_integrable C₀ σ hSmooth P _ _ i)
      (arakelovBergE_integrable hJ1 hR hw c om i)]
    congr 1
    funext z
    exact arakelovBerg_density_eq hJ1 hR hw c om i z
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib]
  have hA : (∑ i : P.frames, ∫ z, complexFibreSupportedScalarFormPairingDensity C₀ σ hSmooth P
      (complexFibreGlobalScalarDbar C₀ σ hSmooth (arakelovBergS hJ1 hR hw c))
      (complexFibreHolomorphicOneFormConjugate C₀ σ hSmooth om) i z) = 0 :=
    arakelovScalarPairing_dbar_conj_eq_zero C₀ σ hSmooth P A _ om
  have hKs : ∀ {p : Pt}, p ∈ (Φ (ix x)).symm '' tsupport c.χ → p ∈ (Φ (ix x)).source := by
    rintro p ⟨k, hk, rfl⟩
    exact (Φ (ix x)).map_target (hR.2.1 (c.sub hk))
  have hB := complexFibreSupportedDensity_partition_integral C₀ σ hSmooth _ P (ix x) E
    (fun j z hz => by
      change arakelovBergE _ _ _ j z = 0
      unfold arakelovBergE
      rw [if_neg hz])
    (fun j z hz hs => arakelovBergE_eq_zero hJ1 hR hw c om j hz fun h => hs (hKs h))
    (fun j z hz => arakelovBergE_transport hJ1 hR hw c om j hz)
    (fun i => arakelovBergE_integrable hJ1 hR hw c om i)
  rw [hA, zero_add, hB]
  have hE : (fun z => E (ix x) z) =
      fun z => conj (-(1 / 2 : ℂ) * ((z - w)⁻¹ * localDbar (arakelovBergPsi c om x) z)) := by
    funext z
    exact arakelovBergE_chart_eq hJ1 hR hw c om z
  rw [hE, integral_conj, integral_const_mul,
    complexFibreRR_cauchyPompeiu (arakelovBergPsi_hasCompactSupport c om x)
      ((arakelovBergPsi_contDiff hR c om).of_le (by simp)) w]
  have hψw : arakelovBergPsi c om x w = om.val (ix x) w := by
    simp [arakelovBergPsi, c.one.self_of_nhds]
  rw [hψw]
  simp only [map_mul, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.star_def]
  push_cast
  ring

/-! ### MBerg -/

/-- **The representation Prop** (conditional on the off-diagonal continuity part of MJR). -/
theorem arakelovGreenMixedKernelRepresentation_of_offDiagonal
    (hJ1 : ArakelovGreenOffDiagonalContinuity C σ hSmooth P A hConnected) :
    ArakelovGreenMixedKernelRepresentation C σ hSmooth P A hConnected := by
  intro x N H hR w hw
  exact ⟨arakelovBergmanKernelForm hJ1 hR hw,
    fun z hz => arakelovBergmanKernelForm_val_chart hJ1 hR hw hz,
    fun om => arakelovBergmanKernelForm_inner hJ1 hR hw om⟩

/-- **MBerg**: the Bergman identity `∂_z ∂̄_w H = (π/2) Σ_a ω_a(z) conj ω_a(w)`, conditional on
the off-diagonal joint continuity of `log G` (part of `ArakelovGreenJointRegularity`, MJR). -/
theorem arakelovGreenBergmanIdentity_of_offDiagonal
    (hJ1 : ArakelovGreenOffDiagonalContinuity C σ hSmooth P A hConnected) :
    ArakelovGreenBergmanIdentity C σ hSmooth P A hConnected :=
  arakelovGreenBergmanIdentity_of_representation C σ hSmooth P A hConnected
    (arakelovGreenMixedKernelRepresentation_of_offDiagonal hJ1)

/-- **MBerg**, from `ArakelovGreenJointRegularity` (MJR). -/
theorem arakelovGreenBergmanIdentity_of_jointRegularity
    (hJ : ArakelovGreenJointRegularity C₀ σ hSmooth P A hConnected) :
    ArakelovGreenBergmanIdentity C σ hSmooth P A hConnected :=
  arakelovGreenBergmanIdentity_of_offDiagonal hJ.1

end ArithCoh.Faltings.RiemannRochConstruction
