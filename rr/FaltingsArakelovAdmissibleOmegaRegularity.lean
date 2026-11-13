import FaltingsArakelovAdmissibleOmegaRegularitySlice
import FaltingsArakelovAdmissibleOmegaRegularityHarmonic
import FaltingsArakelovVolumeKernelFamily

/-! # MDR: diagonal regularization of `log G`, from joint continuity

## What is proved

`arakelovGreenDiagonalRegularizationSmooth_of_jointRegularity`: from the named Prop
`ArakelovGreenJointRegularity` (MJR, rr/FaltingsArakelovVolumeKernelFamily.lean; carried as a
hypothesis until MJR lands), at every point `x`, in the canonical chart `z_x`,
`log G(z, w) = log |w - z| + H(z, w)` with `H` **`C^∞`** on `N × N`, `z_x(x) ∈ N`.

Route (roadmap §1b, MDR): put `H(z, w) = h(z_x⁻¹ z, z_x⁻¹ w)` with `h` the jointly continuous
remainder of MJR. Every slice `H(z, ·)` is smooth with `Δ_w H(z, w) = -2π A(w)/V` independently
of `z` (rr/FaltingsArakelovAdmissibleOmegaRegularitySlice.lean); `H` is symmetric (reciprocity).
So `H(z, w) - H(z₁, w) - H(z, z₁)` is separately harmonic and jointly continuous, hence `C^∞` by
the mollifier mean value property (rr/FaltingsArakelovAdmissibleOmegaRegularityHarmonic.lean).

## Why the smooth form, and not literally `ArakelovGreenDiagonalRegularization`

`ArakelovGreenRegularPartOn` (rr/FaltingsArakelovAdmissibleOmegaResidue.lean) asks for
`ContDiffOn ℝ ⊤ H (N ×ˢ N)`. In the current Mathlib, `⊤ : WithTop ℕ∞` is `ω`, i.e. **real
analyticity**, not `C^∞` (`∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)`). The docstrings there say
"real-smooth", and every consumer only uses `C²`. Real analyticity of `H` forces, through
`Δ_w H = -2π A / V`, real analyticity of the area density `A` in the chart
(`arakelovGreenDiagonalRegularization_weight_analyticAt` below), which fails for a general smooth
`ComplexFibreSmoothAreaDensity`. So the Prop as literally written is not provable for general `A`;
`ArakelovGreenDiagonalRegularizationSmooth` is the same statement with `∞` in place of `⊤`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped Topology Classical ContDiff
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance arakelovOmegaRegPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance arakelovOmegaRegPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ

variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

local notation "GA" => complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth P A
  hConnected

/-- `ArakelovGreenRegularPartOn` with `C^∞` (`∞`) in place of `ω` (`⊤`). -/
def ArakelovGreenRegularPartSmoothOn (x : Pt) (N : Set ℂ) (H : ℂ × ℂ → ℝ) : Prop :=
  IsOpen N ∧ N ⊆ (arakelovOmegaChart C σ hSmooth x).target ∧
    ContDiffOn ℝ ∞ H (N ×ˢ N) ∧
    ∀ z ∈ N, ∀ w ∈ N, z ≠ w →
      Real.log (GA ((arakelovOmegaChart C σ hSmooth x).symm z)
        ((arakelovOmegaChart C σ hSmooth x).symm w)) = Real.log ‖w - z‖ + H (z, w)

/-- `ArakelovGreenDiagonalRegularization` with `C^∞` (`∞`) in place of `ω` (`⊤`). -/
def ArakelovGreenDiagonalRegularizationSmooth : Prop :=
  ∀ x : Pt, ∃ N : Set ℂ, ∃ H : ℂ × ℂ → ℝ, arakelovOmegaChart C σ hSmooth x x ∈ N ∧
    ArakelovGreenRegularPartSmoothOn C σ hSmooth P A hConnected x N H

/-- The literal Prop implies the smooth one. -/
theorem arakelovGreenRegularPartSmoothOn_of_regularPartOn {x : Pt} {N : Set ℂ}
    {H : ℂ × ℂ → ℝ} (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) :
    ArakelovGreenRegularPartSmoothOn C σ hSmooth P A hConnected x N H :=
  ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2⟩

/-- **MDR, at one point** (conditional on the named Prop `ArakelovGreenJointRegularity`, MJR). -/
theorem arakelovGreenRegularPartSmooth_of_jointRegularity
    (hJ : ArakelovGreenJointRegularity C₀ σ hSmooth P A hConnected) (x : Pt) :
    ∃ N : Set ℂ, ∃ H : ℂ × ℂ → ℝ, arakelovOmegaChart C σ hSmooth x x ∈ N ∧
      ArakelovGreenRegularPartSmoothOn C σ hSmooth P A hConnected x N H := by
  obtain ⟨U, hU, -, h, hhc, hhrel⟩ := hJ.2 x
  let φ := arakelovOmegaChart C σ hSmooth x
  have hxs : x ∈ φ.source :=
    complexFibreLineFrameChart_mem_source C₀ σ hSmooth _ (complexFibreCanonicalUnitFrameChart C₀ σ x)
  let N : Set ℂ := φ.target ∩ φ.symm ⁻¹' interior U
  have hNo : IsOpen N := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target isOpen_interior
  have hNt : N ⊆ φ.target := fun z hz => hz.1
  have hNU : ∀ z ∈ N, φ.symm z ∈ U := fun z hz => interior_subset hz.2
  have hxN : φ x ∈ N := by
    refine ⟨φ.map_source hxs, ?_⟩
    change φ.symm (φ x) ∈ interior U
    rw [φ.left_inv hxs]
    exact mem_interior_iff_mem_nhds.mpr hU
  let H : ℂ × ℂ → ℝ := fun p => h (φ.symm p.1, φ.symm p.2)
  have hrel : ∀ z ∈ N, ∀ w ∈ N, z ≠ w →
      Real.log (GA (φ.symm z) (φ.symm w)) = Real.log ‖w - z‖ + H (z, w) := by
    intro z hz w hw hzw
    have hne : φ.symm z ≠ φ.symm w := fun e => hzw (φ.symm.injOn hz.1 hw.1 e)
    have h1 := hhrel _ (hNU z hz) _ (hNU w hw) hne
    have e1 : arakelovGreenPoleChart C₀ σ hSmooth x (φ.symm z) = z := φ.right_inv hz.1
    have e2 : arakelovGreenPoleChart C₀ σ hSmooth x (φ.symm w) = w := φ.right_inv hw.1
    rw [e1, e2, norm_sub_rev] at h1
    exact h1
  have hcont : ContinuousOn H (N ×ˢ N) :=
    hhc.comp ((φ.continuousOn_symm.mono hNt).prodMap (φ.continuousOn_symm.mono hNt))
      (fun p hp => ⟨hNU _ hp.1, hNU _ hp.2⟩)
  have hscont : ∀ z ∈ N, ContinuousOn (fun w => H (z, w)) N := fun z hz =>
    hcont.comp (continuousOn_const.prodMk continuousOn_id) (fun w hw => ⟨hz, hw⟩)
  have hsymm : ∀ z ∈ N, ∀ w ∈ N, H (z, w) = H (w, z) := by
    intro z hz w hw
    by_cases hzw : z = w
    · rw [hzw]
    · have h1 := hrel z hz w hw hzw
      have h2 := hrel w hw z hz (Ne.symm hzw)
      rw [complexFibreMultiplicativeGreen_reciprocity, norm_sub_rev] at h1
      linarith
  refine ⟨N, H, hxN, hNo, hNt, ?_, hrel⟩
  exact arakelovSymmetricSlices_contDiffOn hNo hcont hsymm
    (fun z hz w hw => arakelovGreenSlice_contDiffAt hNo hNt hrel hscont hz hw)
    (fun z hz w hw => arakelovGreenSlice_laplacian hNo hNt hrel hscont hz hw)

/-- **MDR** (conditional on the named Prop `ArakelovGreenJointRegularity`, MJR):
the `C^∞` diagonal regularization of `log G` holds at every point. -/
theorem arakelovGreenDiagonalRegularizationSmooth_of_jointRegularity
    (hJ : ArakelovGreenJointRegularity C₀ σ hSmooth P A hConnected) :
    ArakelovGreenDiagonalRegularizationSmooth C σ hSmooth P A hConnected :=
  arakelovGreenRegularPartSmooth_of_jointRegularity C σ hSmooth P A hConnected hJ

/-! ### The literal (`ω`) Prop forces a real-analytic area density -/

/-- **Obstruction** (why `ArakelovGreenRegularPartOn` was corrected from `⊤ = ω` to `∞`). If `H`
satisfies `ArakelovGreenRegularPartOn` and is moreover real analytic on `N × N`, then the area coefficient `A` of the chart at `x` is real analytic on `N`: the slice
`H(z, ·)` is analytic and its Laplacian is `-2π A / V`. -/
theorem arakelovGreenRegularPartOn_weight_analyticAt {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H)
    (hω : ContDiffOn ℝ ω H (N ×ˢ N)) {z : ℂ} (hz : z ∈ N) :
    AnalyticAt ℝ (A.weight (complexFibreCanonicalUnitFrameChart C₀ σ x)) z := by
  have hNN : IsOpen (N ×ˢ N) := hR.1.prod hR.1
  have hHa : AnalyticOnNhd ℝ H (N ×ˢ N) :=
    (hNN.analyticOn_iff_analyticOnNhd).mp hω.analyticOn
  let f : ℂ → ℂ := fun η => (H (z, η) : ℂ)
  have hfa : AnalyticAt ℝ f z :=
    Complex.ofRealCLM.analyticAt _ |>.comp
      ((hHa (z, z) ⟨hz, hz⟩).comp (analyticAt_const.prod analyticAt_id))
  have h2 : AnalyticAt ℝ (fderiv ℝ (fderiv ℝ f)) z := hfa.fderiv.fderiv
  have hev1 : ∀ v : ℂ, AnalyticAt ℝ (fun η => fderiv ℝ (fderiv ℝ f) η v v) z := fun v => by
    let ev₁ : (ℂ →L[ℝ] ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) := ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℂ) v
    let ev₂ : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ v
    have h3 := (ev₁.analyticAt (fderiv ℝ (fderiv ℝ f) z)).comp h2
    have h4 := (ev₂.analyticAt _).comp h3
    exact h4
  have hL : AnalyticAt ℝ (localEuclideanLaplacian f) z := (hev1 1).add (hev1 Complex.I)
  let V := Measure.real (complexFibreGlobalAreaMeasure C₀ σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) P A) univ
  have hV : V ≠ 0 := complexFibreGlobalAreaMeasure_real_univ_ne_zero C₀ σ hSmooth _ P A x
  have hre : AnalyticAt ℝ (fun η => -(V / (2 * Real.pi)) * (localEuclideanLaplacian f η).re) z :=
    analyticAt_const.mul ((Complex.reCLM.analyticAt _).comp hL)
  refine hre.congr ?_
  filter_upwards [hR.1.mem_nhds hz] with w hw
  rw [arakelovGreenRegularPart_laplacian₂ C σ hSmooth P A hConnected hR hz hw, Complex.ofReal_re]
  field_simp
  exact mul_div_cancel_left₀ _ hV

/-- **MDR closes the named Prop** (after the `⊤ → ∞` correction of `ArakelovGreenRegularPartOn`):
conditional only on `ArakelovGreenJointRegularity` (MJR). -/
theorem arakelovGreenDiagonalRegularization_of_jointRegularity
    (hJ : ArakelovGreenJointRegularity C₀ σ hSmooth P A hConnected) :
    ArakelovGreenDiagonalRegularization C σ hSmooth P A hConnected :=
  arakelovGreenDiagonalRegularizationSmooth_of_jointRegularity C σ hSmooth P A hConnected hJ

end ArithCoh.Faltings.RiemannRochConstruction
