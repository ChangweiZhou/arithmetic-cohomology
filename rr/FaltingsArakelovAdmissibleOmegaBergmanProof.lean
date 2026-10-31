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
    exact (Metric.closedBall_subset_ball (by linarith)).trans hb
  · filter_upwards [Metric.ball_mem_nhds w (by positivity : (0 : ℝ) < ε / 4)] with z hz
    exact f.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)

theorem ArakelovBergCutoff.mem_tsupport {N : Set ℂ} {w : ℂ} (c : ArakelovBergCutoff N w) :
    w ∈ tsupport c.χ :=
  subset_tsupport _ (by rw [Function.mem_support, c.one.self_of_nhds]; exact one_ne_zero)

theorem ArakelovBergCutoff.eventually_zero {N : Set ℂ} {w : ℂ} (c : ArakelovBergCutoff N w)
    {z : ℂ} (hz : z ∉ tsupport c.χ) : ∀ᶠ y in 𝓝 z, c.χ y = 0 :=
  (isClosed_tsupport c.χ).isOpen_compl.mem_nhds hz |>.mono fun y hy =>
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
  rw [(arakelovBergEta_chart_eventuallyEq hR hw hy hyw).self_of_nhds]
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

end ArithCoh.Faltings.RiemannRochConstruction
