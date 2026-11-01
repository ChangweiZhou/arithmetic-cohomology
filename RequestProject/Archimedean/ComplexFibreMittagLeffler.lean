module

public import RequestProject.Archimedean.ComplexFibreMittagLefflerForm
public import RequestProject.Archimedean.ChartCompactTargetCutoff
public import RequestProject.Archimedean.ChartHolomorphicTestStokes
public import RequestProject.Archimedean.ChartDbarKernel
public import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance
public import RequestProject.Archimedean.ComplexFibreIntegratedAdjointSmoothRegularity
public import RequestProject.Archimedean.ComplexFibreOriginalPatchEnergy
public import RequestProject.Archimedean.ComplexFibreLineEnergyChangeVariables

/-!
# MDol (1)–(2): Mittag-Leffler on `X_σ` and base-point-freeness of the canonical system

`complexFibreMittagLefflerSimplePole_holds`: **Mittag-Leffler for a simple pole.** If every
holomorphic one-form on `X_σ` vanishes at `p`, there is a meromorphic function on `X_σ`
with a single simple pole, at `p`.

Construction (roadmap §1b, MDol): pick a frame `i₀` whose partition weight is positive at
`p`, put `z₀ = φ_{i₀} p` and a cutoff `χ` equal to `1` near `z₀`, compactly supported in
the positive target. Then `h = χ/(z - z₀)` has `∂̄h = ξ = ∂̄χ/(z - z₀)`, a smooth compactly
supported chart coefficient. Its pairing with every complementary holomorphic section `t`
is `∫ ∂̄χ · t/(z - z₀) = 0` by compact-test Stokes, because `t(z₀) = 0` (the obstruction:
`t` corrected by the unit is a holomorphic one-form, which vanishes at `p`). Dolbeault
solvability (`complexFibreMLChartForm_exists_dbar_primitive`) gives a global smooth section
`s` with `∂̄ s = ξ dz̄`. The function `f = (h - s)/u` (with `u` the unit coefficient) is
chart-invariant, holomorphic off `p` (it is `∂̄`-closed), and has a simple pole at `p`.

`complexFibreCanonicalBasePointFreeness_holds`: with the eigenvector argument of
`ComplexFibreMittagLefflerCore`, on a preconnected `X_σ` this proves
`ComplexFibreCanonicalBasePointFreeness`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance mittagLefflerPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-! ### Plane lemmas -/

/-- The difference quotient of a holomorphic function is holomorphic. -/
theorem complexFibreML_analyticOnNhd_dslope {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) {a : ℂ} (ha : a ∈ U) : AnalyticOnNhd ℂ (dslope f a) U := by
  intro w hw
  by_cases hwa : w = a
  · subst hwa
    obtain ⟨P, hP⟩ := hf w hw
    exact hP.has_fpower_series_dslope_fslope.analyticAt
  · have h1 : AnalyticAt ℂ (fun x => (x - a)⁻¹ * (f x - f a)) w :=
      ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hwa)).mul
        ((hf w hw).sub analyticAt_const)
    refine h1.congr ?_
    filter_upwards [eventually_ne_nhds hwa] with x hx
    rw [dslope_of_ne _ hx, slope_def_field, div_eq_inv_mul]

/-- A smooth function with vanishing `∂̄` near a point is holomorphic there. -/
theorem complexFibreML_analyticAt_of_localDbar {F : ℂ → ℂ} {z : ℂ}
    (h : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ F w ∧ localDbar F w = 0) : AnalyticAt ℂ F z := by
  obtain ⟨V, hVsub, hVo, hzV⟩ := mem_nhds_iff.mp h
  have hdiff : DifferentiableOn ℝ F V := fun w hw =>
    ((hVsub hw).1.differentiableAt (by simp)).differentiableWithinAt
  have hzero : ∀ w ∈ V, localDbarForm F w = 0 := by
    intro w hw
    rw [localDbarForm, (hVsub hw).2]
    exact (form01_eq_zero_iff 0).mpr rfl
  exact (localDbarForm_eq_zero_on_iff_analyticOnNhd hVo hdiff).mp hzero z hzV

section Plane

variable {Ω : Opens ℂ} (χ : 𝓓(Ω, ℂ)) (z₀ : ℂ)

/-- The coefficient `∂̄χ/(z - z₀)`. -/
def complexFibreMLξ : ℂ → ℂ := fun w => localDbar χ w * (w - z₀)⁻¹

/-- The singular local function `χ/(z - z₀)`. -/
def complexFibreMLq : ℂ → ℂ := fun w => χ w * (w - z₀)⁻¹

variable {χ z₀} (hχ1 : ∀ᶠ w in 𝓝 z₀, χ w = 1)
include hχ1

theorem complexFibreML_localDbar_cutoff_eventually_zero :
    ∀ᶠ w in 𝓝 z₀, localDbar χ w = 0 := by
  filter_upwards [hχ1.eventually_nhds] with y hy
  have hfd : fderiv ℝ (⇑χ) y = 0 := by
    have hy' : (⇑χ) =ᶠ[𝓝 y] fun _ => (1 : ℂ) := hy
    rw [hy'.fderiv_eq]
    exact fderiv_const_apply _
  simp only [localDbar, hfd, map_zero]

theorem complexFibreMLξ_eventually_zero : ∀ᶠ w in 𝓝 z₀, complexFibreMLξ χ z₀ w = 0 := by
  filter_upwards [complexFibreML_localDbar_cutoff_eventually_zero hχ1] with w hw
  simp only [complexFibreMLξ, hw, zero_mul]

theorem complexFibreMLξ_contDiff : ContDiff ℝ ∞ (complexFibreMLξ χ z₀) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = z₀
  · subst hw
    exact contDiffAt_const.congr_of_eventuallyEq (complexFibreMLξ_eventually_zero hχ1)
  · have h1 : ContDiffAt ℝ ∞ (fun x => localDbar χ x) w := (chartDbar Ω χ).contDiff.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun x : ℂ => (x - z₀)⁻¹) w :=
      (contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr hw)
    exact h1.mul h2

omit hχ1 in
theorem complexFibreMLξ_tsupport : tsupport (complexFibreMLξ χ z₀) ⊆ tsupport χ :=
  (tsupport_mul_subset_left (f := fun x => localDbar χ x)).trans (chartDbar_support Ω χ)

omit hχ1 in
theorem complexFibreMLξ_hasCompactSupport : HasCompactSupport (complexFibreMLξ χ z₀) :=
  (chartDbar Ω χ).hasCompactSupport.mul_right

omit hχ1 in
/-- Away from `z₀`, `∂̄(χ/(z - z₀)) = ξ`. -/
theorem complexFibreMLq_localDbar {w : ℂ} (hw : w ≠ z₀) :
    localDbar (complexFibreMLq χ z₀) w = complexFibreMLξ χ z₀ w := by
  have hd : HasDerivAt (fun y : ℂ => (y - z₀)⁻¹) (-1 / (w - z₀) ^ 2) w :=
    ((hasDerivAt_id' w).sub_const z₀).inv (sub_ne_zero.mpr hw)
  exact localDbar_mul_of_hasDerivAt
    ((χ.contDiff.differentiable (by simp)) w) hd

omit hχ1 in
theorem complexFibreMLq_contDiffAt {w : ℂ} (hw : w ≠ z₀) :
    ContDiffAt ℝ ∞ (complexFibreMLq χ z₀) w :=
  χ.contDiff.contDiffAt.mul ((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr hw))

/-- Near `z₀`, `q = 1/(z - z₀)`. -/
theorem complexFibreMLq_eventually :
    ∀ᶠ w in 𝓝 z₀, complexFibreMLq χ z₀ w = (w - z₀)⁻¹ := by
  filter_upwards [hχ1] with w hw
  simp only [complexFibreMLq, hw, one_mul]

/-- **Vanishing of the Mittag-Leffler obstruction.** A function holomorphic on `Ω` and
vanishing at `z₀ ∈ Ω` pairs to zero with `ξ`. -/
theorem complexFibreMLξ_integral_eq_zero {t : ℂ → ℂ} (ht : AnalyticOnNhd ℂ t Ω)
    (hz₀ : z₀ ∈ Ω) (ht0 : t z₀ = 0) : ∫ z, t z * complexFibreMLξ χ z₀ z = 0 := by
  have hh := complexFibreML_analyticOnNhd_dslope ht hz₀
  have hpt : (fun z => t z * complexFibreMLξ χ z₀ z) =
      fun z => localDbar χ z * dslope t z₀ z := by
    funext z
    by_cases hz : z = z₀
    · subst hz
      have h0 := (complexFibreML_localDbar_cutoff_eventually_zero hχ1).self_of_nhds
      simp only [complexFibreMLξ, h0, zero_mul, mul_zero]
    · rw [dslope_of_ne _ hz, slope_def_field, ht0, sub_zero, complexFibreMLξ]
      have hd : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
      field_simp
  rw [hpt]
  exact integral_localDbar_test_mul_analytic_eq_zero χ _ hh

end Plane

/-! ### The section `s` and the meromorphic function -/

section Assembly

variable (i₀ : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
  {Ω : Opens ℂ} (χ : 𝓓(Ω, ℂ)) (z₀ : ℂ)
  (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) ⊤)

open Classical in
/-- The transported section `χ/(z - z₀)`, zero outside the chart `i₀`. -/
def complexFibreMLHsec (j : I) (z : ℂ) : ℂ :=
  if (φ j).symm z ∈ (φ i₀).source then
    complexFibreLineFrameCoefficient C σ hSmooth O j i₀ z *
      complexFibreMLq χ z₀ ((φ i₀) ((φ j).symm z))
  else 0

/-- The coefficient of the meromorphic function `(h - s)/u`. -/
def complexFibreMLCoeff (j : I) (z : ℂ) : ℂ :=
  (complexFibreMLHsec C σ hSmooth i₀ χ z₀ j z - complexFibreOriginalLineCoefficient C σ hSmooth O s j z) /
    complexFibreCanonicalUnitCoefficient C σ hSmooth j z

theorem complexFibreMLHsec_transition (j k : I) {z : ℂ}
    (hjk : z ∈ ((φ j).symm.trans (φ k)).source) :
    complexFibreMLHsec C σ hSmooth i₀ χ z₀ j z =
      complexFibreLineFrameCoefficient C σ hSmooth O j k z *
        complexFibreMLHsec C σ hSmooth i₀ χ z₀ k (((φ j).symm.trans (φ k)) z) := by
  have hkinv : (φ k).symm (((φ j).symm.trans (φ k)) z) = (φ j).symm z :=
    (φ k).left_inv hjk.2
  by_cases hi : (φ j).symm z ∈ (φ i₀).source
  · have hc : complexFibreLineFrameCoefficient C σ hSmooth O j k z *
        complexFibreLineFrameCoefficient C σ hSmooth O k i₀ (((φ j).symm.trans (φ k)) z) =
        complexFibreLineFrameCoefficient C σ hSmooth O j i₀ z :=
      complexFibreLineFrameCoefficient_comp_transport C σ hSmooth O j k i₀ z hjk hi
    rw [complexFibreMLHsec, complexFibreMLHsec, hkinv, if_pos hi, if_pos hi, ← mul_assoc, hc]
  · rw [complexFibreMLHsec, complexFibreMLHsec, hkinv, if_neg hi, if_neg hi, mul_zero]

theorem complexFibreMLCoeff_transition (j k : I) {z : ℂ}
    (hjk : z ∈ ((φ j).symm.trans (φ k)).source) :
    complexFibreMLCoeff C σ hSmooth i₀ χ z₀ s j z =
      complexFibreMLCoeff C σ hSmooth i₀ χ z₀ s k (((φ j).symm.trans (φ k)) z) := by
  have hg := complexFibreLineFrameCoefficient_ne_zero C σ hSmooth O j k z hjk
  rw [complexFibreMLCoeff, complexFibreMLCoeff,
    complexFibreMLHsec_transition C σ hSmooth i₀ χ z₀ j k hjk,
    complexFibreOriginalLineCoefficient_transition C σ hSmooth O s j k hjk,
    complexFibreCanonicalUnitCoefficient_overlap C σ hSmooth j k z hjk, ← mul_sub,
    mul_div_mul_left _ _ hg]

variable (hχs : (Ω : Set ℂ) ⊆ (complexFibreLineFrameChart C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) i₀).target)
  (hsd : ∀ (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (z : ℂ), z ∈ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) j).target →
    localDbar (complexFibreOriginalLineCoefficient C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) s j) z =
      complexFibreMLFormCoeff C σ hSmooth i₀ (complexFibreMLξ χ z₀) j z)

include hsd

omit hsd in
theorem complexFibreMLlineCoeff_contDiffAt (j : I) {z : ℂ} (hz : z ∈ (φ j).target) :
    ContDiffAt ℝ ∞ (complexFibreOriginalLineCoefficient C σ hSmooth O s j) z :=
  (complexFibreOriginalLineCoefficient_contDiffOn C σ hSmooth O s j).contDiffAt
    ((φ j).open_target.mem_nhds hz)

/-- In the chart `i₀`, `q - s_{i₀}` is holomorphic away from `z₀`. -/
theorem complexFibreML_e₀_analyticAt {y : ℂ} (hy : y ∈ (φ i₀).target) (hy0 : y ≠ z₀) :
    AnalyticAt ℂ (fun w => complexFibreMLq χ z₀ w - complexFibreOriginalLineCoefficient C σ hSmooth O s i₀ w) y := by
  apply complexFibreML_analyticAt_of_localDbar
  filter_upwards [(φ i₀).open_target.mem_nhds hy, eventually_ne_nhds hy0] with w hw hw0
  have hq := complexFibreMLq_contDiffAt (χ := χ) hw0
  have hsc := complexFibreMLlineCoeff_contDiffAt C σ hSmooth s i₀ hw
  refine ⟨hq.sub hsc, ?_⟩
  have hfd : fderiv ℝ (fun w => complexFibreMLq χ z₀ w - complexFibreOriginalLineCoefficient C σ hSmooth O s i₀ w) w =
      fderiv ℝ (complexFibreMLq χ z₀) w - fderiv ℝ (complexFibreOriginalLineCoefficient C σ hSmooth O s i₀) w :=
    fderiv_sub (hq.differentiableAt (by simp)) (hsc.differentiableAt (by simp))
  have h1 : localDbar (complexFibreOriginalLineCoefficient C σ hSmooth O s i₀) w = complexFibreMLξ χ z₀ w := by
    rw [hsd i₀ w hw, complexFibreMLFormCoeff_self C σ hSmooth i₀ _ hw]
  have h2 := complexFibreMLq_localDbar (χ := χ) hw0
  unfold localDbar at h1 h2 ⊢
  rw [hfd, map_sub, h1, h2, sub_self]

/-- `s_{i₀}` is holomorphic near `z₀`, where `ξ = 0`. -/
theorem complexFibreML_sc_analyticAt_center (hχ1 : ∀ᶠ w in 𝓝 z₀, χ w = 1)
    (hz₀ : z₀ ∈ (φ i₀).target) :
    AnalyticAt ℂ (complexFibreOriginalLineCoefficient C σ hSmooth O s i₀) z₀ := by
  apply complexFibreML_analyticAt_of_localDbar
  filter_upwards [(φ i₀).open_target.mem_nhds hz₀, complexFibreMLξ_eventually_zero hχ1]
    with w hw hξ
  refine ⟨complexFibreMLlineCoeff_contDiffAt C σ hSmooth s i₀ hw, ?_⟩
  rw [hsd i₀ w hw, complexFibreMLFormCoeff_self C σ hSmooth i₀ _ hw, hξ]

include hχs in
/-- **Holomorphy of `f` away from `p`.** -/
theorem complexFibreMLCoeff_analyticAt {p : ComplexRationalPoint C σ}
    (hp : p ∈ (φ i₀).source) (hz₀ : z₀ = (φ i₀) p) (j : I) {z : ℂ}
    (hz : z ∈ (φ j).target) (hzp : (φ j).symm z ≠ p) :
    AnalyticAt ℂ (complexFibreMLCoeff C σ hSmooth i₀ χ z₀ s j) z := by
  letI := complexRationalPoint_t2Space C σ
  have hu := complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth j z hz
  have hu0 := complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth j z hz
  suffices he : AnalyticAt ℂ (fun w => complexFibreMLHsec C σ hSmooth i₀ χ z₀ j w -
      complexFibreOriginalLineCoefficient C σ hSmooth O s j w) z from he.div hu hu0
  let Kχ : Set (ComplexRationalPoint C σ) := (φ i₀).symm '' tsupport χ
  have hKsub : Kχ ⊆ (φ i₀).source := by
    rintro _ ⟨y, hy, rfl⟩
    exact (φ i₀).map_target (hχs (χ.tsupport_subset hy))
  by_cases hK : (φ j).symm z ∈ Kχ
  · -- inside the chart `i₀`
    have hzT : z ∈ ((φ j).symm.trans (φ i₀)).source := ⟨hz, hKsub hK⟩
    have hTz0 : ((φ j).symm.trans (φ i₀)) z ≠ z₀ := by
      intro h
      apply hzp
      rw [hz₀] at h
      exact (φ i₀).injOn (hKsub hK) hp h
    have he₀ := complexFibreML_e₀_analyticAt C σ hSmooth i₀ χ z₀ s hsd
      ((φ i₀).map_source (hKsub hK)) hTz0
    have hTan := complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O j i₀
    have hgan := complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth O j i₀
    have hR : AnalyticAt ℂ (fun w => complexFibreLineFrameCoefficient C σ hSmooth O j i₀ w *
        (complexFibreMLq χ z₀ (((φ j).symm.trans (φ i₀)) w) -
          complexFibreOriginalLineCoefficient C σ hSmooth O s i₀ (((φ j).symm.trans (φ i₀)) w))) z :=
      (hgan z hzT).mul (AnalyticAt.comp (f := ⇑((φ j).symm.trans (φ i₀))) he₀ (hTan z hzT))
    refine hR.congr ?_
    filter_upwards [((φ j).symm.trans (φ i₀)).open_source.mem_nhds hzT] with w hw
    rw [complexFibreMLHsec, if_pos (show (φ j).symm w ∈ (φ i₀).source from hw.2),
      complexFibreOriginalLineCoefficient_transition C σ hSmooth O s j i₀ hw, mul_sub]
    rfl
  · -- away from the support of the cutoff
    have hclosed : IsClosed Kχ :=
      (χ.hasCompactSupport.image_of_continuousOn
        ((φ i₀).continuousOn_symm.mono (fun y hy => hχs (χ.tsupport_subset hy)))).isClosed
    have hpull : ∀ᶠ w in 𝓝 z, (φ j).symm w ∉ Kχ :=
      ((φ j).continuousAt_symm hz).eventually (hclosed.isOpen_compl.mem_nhds hK)
    have hH0 : ∀ w, (φ j).symm w ∉ Kχ → complexFibreMLHsec C σ hSmooth i₀ χ z₀ j w = 0 := by
      intro w hw
      by_cases hs : (φ j).symm w ∈ (φ i₀).source
      · have hχ0 : χ ((φ i₀) ((φ j).symm w)) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro h
          exact hw ⟨_, h, (φ i₀).left_inv hs⟩
        rw [complexFibreMLHsec, if_pos hs, complexFibreMLq, hχ0, zero_mul, mul_zero]
      · rw [complexFibreMLHsec, if_neg hs]
    have hsc : AnalyticAt ℂ (complexFibreOriginalLineCoefficient C σ hSmooth O s j) z := by
      apply complexFibreML_analyticAt_of_localDbar
      filter_upwards [(φ j).open_target.mem_nhds hz, hpull] with w hw hwK
      refine ⟨complexFibreMLlineCoeff_contDiffAt C σ hSmooth s j hw, ?_⟩
      rw [hsd j w hw]
      apply complexFibreMLFormCoeff_of_not_mem
      rintro ⟨y, hy, hyw⟩
      exact hwK ⟨y, complexFibreMLξ_tsupport hy, hyw⟩
    refine hsc.neg.congr ?_
    filter_upwards [hpull] with w hw
    rw [hH0 w hw, zero_sub]
    rfl

/-- **The simple pole at `p`, in every chart containing `p`.** -/
theorem complexFibreMLCoeff_pole (hχ1 : ∀ᶠ w in 𝓝 z₀, χ w = 1)
    {p : ComplexRationalPoint C σ} (hp : p ∈ (φ i₀).source) (hz₀ : z₀ = (φ i₀) p)
    (k : I) (hk : p ∈ (φ k).source) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g ((φ k) p) ∧ g ((φ k) p) ≠ 0 ∧
      ∀ᶠ w in 𝓝[≠] ((φ k) p),
        complexFibreMLCoeff C σ hSmooth i₀ χ z₀ s k w = g w / (w - (φ k) p) := by
  set T := (φ k).symm.trans (φ i₀) with hTdef
  have hzk : (φ k) p ∈ T.source := by
    refine ⟨(φ k).map_source hk, ?_⟩
    change (φ k).symm ((φ k) p) ∈ (φ i₀).source
    rw [(φ k).left_inv hk]
    exact hp
  have hTzk : T ((φ k) p) = z₀ := by
    change (φ i₀) ((φ k).symm ((φ k) p)) = z₀
    rw [(φ k).left_inv hk, hz₀]
  have hz₀t : z₀ ∈ (φ i₀).target := hz₀ ▸ (φ i₀).map_source hp
  let G : ℂ → ℂ := fun y => 1 - (y - z₀) * complexFibreOriginalLineCoefficient C σ hSmooth O s i₀ y
  have hG : AnalyticAt ℂ G z₀ :=
    analyticAt_const.sub ((analyticAt_id.sub analyticAt_const).mul
      (complexFibreML_sc_analyticAt_center C σ hSmooth i₀ χ z₀ s hsd hχ1 hz₀t))
  have hTan := complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O k i₀
  obtain ⟨PT, hPT⟩ := hTan ((φ k) p) hzk
  have hds : AnalyticAt ℂ (dslope T ((φ k) p)) ((φ k) p) :=
    hPT.has_fpower_series_dslope_fslope.analyticAt
  have hds0 : dslope T ((φ k) p) ((φ k) p) ≠ 0 := by
    rw [dslope_same]
    exact complexFibreFrameTransition_deriv_ne_zero C σ hSmooth O k i₀ hzk
  have hu := complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth k _
    ((φ k).map_source hk)
  have hu0 := complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth k _ ((φ k).map_source hk)
  have hgan := complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth O k i₀ _ hzk
  have hg0 := complexFibreLineFrameCoefficient_ne_zero C σ hSmooth O k i₀ _ hzk
  have hGT : AnalyticAt ℂ (fun w => G (T w)) ((φ k) p) := by
    have hG' : AnalyticAt ℂ G (T ((φ k) p)) := by rw [hTzk]; exact hG
    exact AnalyticAt.comp (f := ⇑T) hG' (hTan _ hzk)
  refine ⟨fun w => complexFibreLineFrameCoefficient C σ hSmooth O k i₀ w * G (T w) /
      (complexFibreCanonicalUnitCoefficient C σ hSmooth k w * dslope T ((φ k) p) w),
    (hgan.mul hGT).div (hu.mul hds) (mul_ne_zero hu0 hds0), ?_, ?_⟩
  · have hG1 : G (T ((φ k) p)) = 1 := by simp only [G, hTzk, sub_self, zero_mul, sub_zero]
    simp only [hG1, mul_one]
    exact div_ne_zero hg0 (mul_ne_zero hu0 hds0)
  · have hcT : Tendsto T (𝓝 ((φ k) p)) (𝓝 z₀) := by
      have := T.continuousAt hzk
      rwa [ContinuousAt, hTzk] at this
    filter_upwards [nhdsWithin_le_nhds (T.open_source.mem_nhds hzk), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hcT.eventually (complexFibreMLq_eventually hχ1)),
      nhdsWithin_le_nhds ((φ k).open_target.mem_nhds ((φ k).map_source hk))]
      with w hw hwne hqw hwt
    have hwne' : w ≠ (φ k) p := hwne
    have hTw0 : T w - z₀ ≠ 0 := by
      intro h
      apply hwne'
      have h' : (φ i₀) ((φ k).symm w) = (φ i₀) p := by
        rw [← hz₀]
        exact sub_eq_zero.mp h
      have hsym : (φ k).symm w = p := (φ i₀).injOn hw.2 hp h'
      rw [← hsym, (φ k).right_inv hwt]
    have hd : w - (φ k) p ≠ 0 := sub_ne_zero.mpr hwne'
    have huw := complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth k w hwt
    have hslope : dslope T ((φ k) p) w = (T w - z₀) / (w - (φ k) p) := by
      rw [dslope_of_ne _ hwne', slope_def_field, hTzk]
    rw [complexFibreMLCoeff, complexFibreMLHsec,
      if_pos (show (φ k).symm w ∈ (φ i₀).source from hw.2),
      complexFibreOriginalLineCoefficient_transition C σ hSmooth O s k i₀ hw, hslope]
    change (complexFibreLineFrameCoefficient C σ hSmooth O k i₀ w * complexFibreMLq χ z₀ (T w) -
        complexFibreLineFrameCoefficient C σ hSmooth O k i₀ w *
          complexFibreOriginalLineCoefficient C σ hSmooth O s i₀ (T w)) /
        complexFibreCanonicalUnitCoefficient C σ hSmooth k w = _
    rw [hqw]
    simp only [G]
    field_simp

end Assembly

/-! ### Mittag-Leffler and base-point-freeness -/

/-- **MDol (1): Mittag-Leffler on `X_σ`.** At every common zero of the holomorphic
one-forms there is a meromorphic function with a single simple pole. -/
theorem complexFibreMittagLefflerSimplePole_holds :
    ComplexFibreMittagLefflerSimplePole C σ hSmooth := by
  intro p hvan
  -- the frame, the point, the positive target
  obtain ⟨i₀, hpos⟩ := complexFibrePartition_exists_pos C σ hSmooth O
    (complexFibreCanonicalUnitPartition C σ hSmooth) p
  have hp : p ∈ (φ i₀.val).source :=
    complexFibrePartitionPositiveOpen_subset C σ hSmooth O
      (complexFibreCanonicalUnitPartition C σ hSmooth) i₀ hpos
  set Ω := complexFibrePartitionPositiveTarget C σ hSmooth O
    (complexFibreCanonicalUnitPartition C σ hSmooth) i₀ with hΩdef
  have hz₀Ω : (φ i₀.val) p ∈ Ω := by
    refine ⟨(φ i₀.val).map_source hp, ?_⟩
    change 0 < (complexFibreCanonicalUnitPartition C σ hSmooth).weight i₀
      ((φ i₀.val).symm ((φ i₀.val) p))
    rw [(φ i₀.val).left_inv hp]
    exact hpos
  have hΩt : (Ω : Set ℂ) ⊆ (φ i₀.val).target := fun z hz => hz.1
  -- the cutoff
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen _ hz₀Ω
  have hsub : Metric.closedBall ((φ i₀.val) p) (ε / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let χR := chartCompactTargetCutoff Ω _ (isCompact_closedBall _ _) hsub
  let χ : 𝓓(Ω, ℂ) := TestFunction.postcompCLM Complex.ofRealCLM χR
  have hχ1 : ∀ᶠ w in 𝓝 ((φ i₀.val) p), χ w = 1 := by
    have h := (chartCompactTargetCutoff_eq_one_nhds Ω _ (isCompact_closedBall _ _) hsub).filter_mono
      (nhds_le_nhdsSet (Metric.mem_closedBall_self (by linarith : (0 : ℝ) ≤ ε / 2)))
    filter_upwards [h] with w hw
    change ((χR w : ℝ) : ℂ) = 1
    rw [hw, Complex.ofReal_one]
  -- the form and its Dolbeault primitive
  have hξs : tsupport (complexFibreMLξ χ ((φ i₀.val) p)) ⊆ (φ i₀.val).target :=
    complexFibreMLξ_tsupport.trans (χ.tsupport_subset.trans hΩt)
  have hperp : ∀ t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth O,
      ∫ z, t.val i₀.val z * complexFibreMLξ χ ((φ i₀.val) p) z = 0 := by
    intro t
    have ht0 : t.val i₀.val ((φ i₀.val) p) = 0 := by
      have h := hvan (complexFibreComplementaryUnitCorrection C σ hSmooth t) i₀.val hp
      rw [complexFibreComplementaryUnitCorrection_apply] at h
      exact (mul_eq_zero.mp h).resolve_left
        (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth _ _ ((φ i₀.val).map_source hp))
    exact complexFibreMLξ_integral_eq_zero hχ1 ((t.property.1 i₀.val).mono hΩt) hz₀Ω ht0
  obtain ⟨s, hs⟩ := complexFibreMLChartForm_exists_dbar_primitive C σ hSmooth i₀.val
    (complexFibreMLξ χ ((φ i₀.val) p)) (complexFibreMLξ_contDiff hχ1)
    complexFibreMLξ_hasCompactSupport hξs hperp
  have hsd : ∀ (j : I) (z : ℂ), z ∈ (φ j).target →
      localDbar (complexFibreOriginalLineCoefficient C σ hSmooth O s j) z =
        complexFibreMLFormCoeff C σ hSmooth i₀.val (complexFibreMLξ χ ((φ i₀.val) p)) j z := by
    intro j z hz
    have he : complexFibreOriginalLineCoefficient C σ hSmooth O s j =ᶠ[𝓝 z]
        complexFibreOpenLineZeroRepresentative C σ hSmooth O ⊤ s j := by
      filter_upwards [(φ j).open_target.mem_nhds hz] with w hw
      exact complexFibreOriginalLineCoefficient_eq_representative C σ hSmooth O s j hw
    have h1 := complexFibreOriginalLineDbarCoefficient_eq_representative C σ hSmooth O s j hz
    have h2 := complexFibreMLChartForm_coefficient C σ hSmooth i₀.val _
      (complexFibreMLξ_contDiff hχ1) complexFibreMLξ_hasCompactSupport hξs j z
    rw [← hs, complexFibreOriginalFormCoefficient_dbar, h1, if_pos hz] at h2
    rw [← h2]
    unfold localDbar
    rw [he.fderiv_eq]
  -- the meromorphic function
  refine ⟨⟨complexFibreMLCoeff C σ hSmooth i₀.val χ ((φ i₀.val) p) s,
    fun j z hz hzp => complexFibreMLCoeff_analyticAt C σ hSmooth i₀.val χ _ s hΩt hsd hp rfl
      j hz hzp,
    fun j k z hz _ => complexFibreMLCoeff_transition C σ hSmooth i₀.val χ _ s j k hz,
    fun k hk => complexFibreMLCoeff_pole C σ hSmooth i₀.val χ _ s hsd hχ1 hp rfl k hk⟩⟩

/-- **MDol (2): base-point-freeness of the canonical system.** On a preconnected `X_σ`
of genus `g ≥ 1`, the holomorphic one-forms have no common zero. -/
theorem complexFibreCanonicalBasePointFreeness_holds
    [PreconnectedSpace (ComplexRationalPoint C σ)] :
    ComplexFibreCanonicalBasePointFreeness C σ hSmooth :=
  complexFibreCanonicalBasePointFreeness_of_mittagLeffler C σ hSmooth
    (complexFibreMittagLefflerSimplePole_holds C σ hSmooth)

end ArithCoh.Archimedean
