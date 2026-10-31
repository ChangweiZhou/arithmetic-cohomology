import FaltingsArakelovVolumeGreenKernel
import FaltingsArakelovAdmissibleGreen
import RequestProject.Archimedean.ComplexFibreBorelChartIntegral
import RequestProject.Archimedean.ComplexFibreCompact
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # T2-b: a smoothing kernel family with (a)–(d) (M14 follow-up)

`arakelovSmoothingKernels : ArakelovSmoothingKernelFamily C σ hSmooth P A` constructs kernels
`K_n(p, ·)` with Faltings' properties a)–d) (p. 399) for an arbitrary smooth area density `A`.

Construction. For each `p` pick a partition frame `i(p)` with `w_i(p) ≠ 0`, so `p` lies in the
compact set `tsupport w_i` inside the chart `Φ_i`. Choose `δ_i > 0` with the closed
`δ_i`-thickening `M_i` of `Φ_i(tsupport w_i)` inside the chart target, and `m_i > 0` below the
area density on `M_i`. Then, with `r = δ_i/(n+1)`,
`K_n(p, q) = (n+1)² / (π δ_i² · A_i(Φ_i q))` if `|Φ_i q - Φ_i p| < r`, and `0` otherwise.
The "metric" is the chart distance `d(p, q) = |Φ_{i(p)} q - Φ_{i(p)} p| / δ_{i(p)}` (and `1` off
the chart), whose balls form a neighbourhood basis at every `p`.
* a) `K ≥ 0`; b) `∫ K_n(p, ·) dμ_A = 1` (the density cancels: `∫_{ball} 1 dz / (π r²)`);
* c) `K_n(p, q) = 0` if `d(p, q) ≥ 1/(n+1)`; d) `K_n ≤ B (n+1)²`, `B = Σ_i 1/(π δ_i² m_i)`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set Metric
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology Classical
namespace ArithCoh.Faltings.RiemannRochConstruction

section Surface
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovKernelFamilyPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovKernelFamilyPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovKernelFamilyPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "Pt" => ComplexRationalPoint C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "μA" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "Φ" i => complexFibreLineFrameChart C σ hSmooth O (Subtype.val i)

theorem arakelovSmoothing_exists_frame (p : Pt) : ∃ i : P.frames, p ∈ tsupport (P.weight i) := by
  by_contra h
  push_neg at h
  have h0 : ∀ i, P.weight i p = 0 := fun i => image_eq_zero_of_notMem_tsupport (h i)
  have := P.sum_one p
  simp [h0] at this

/-- The frame used at `p`. -/
def arakelovSmoothingFrame (p : Pt) : P.frames :=
  Classical.choose (arakelovSmoothing_exists_frame C σ hSmooth P p)

theorem arakelovSmoothingFrame_mem (p : Pt) :
    p ∈ tsupport (P.weight (arakelovSmoothingFrame C σ hSmooth P p)) :=
  Classical.choose_spec (arakelovSmoothing_exists_frame C σ hSmooth P p)

/-- The compact chart image of the support of `w_i`. -/
def arakelovSmoothingCore (i : P.frames) : Set ℂ := (Φ i) '' tsupport (P.weight i)

theorem arakelovSmoothingCore_isCompact (i : P.frames) :
    IsCompact (arakelovSmoothingCore C σ hSmooth P i) := by
  haveI : CompactSpace Pt := complexRationalPoint_compactSpace C σ
  exact (isClosed_tsupport _).isCompact.image_of_continuousOn
    ((Φ i).continuousOn.mono (P.support i))

theorem arakelovSmoothingCore_subset (i : P.frames) :
    arakelovSmoothingCore C σ hSmooth P i ⊆ (Φ i).target := by
  rintro _ ⟨q, hq, rfl⟩
  exact (Φ i).map_source (P.support i hq)

theorem arakelovSmoothing_exists_delta (i : P.frames) :
    ∃ δ : ℝ, 0 < δ ∧ cthickening δ (arakelovSmoothingCore C σ hSmooth P i) ⊆ (Φ i).target :=
  (arakelovSmoothingCore_isCompact C σ hSmooth P i).exists_cthickening_subset_open
    (Φ i).open_target (arakelovSmoothingCore_subset C σ hSmooth P i)

/-- The thickening radius of frame `i`. -/
def arakelovSmoothingDelta (i : P.frames) : ℝ :=
  Classical.choose (arakelovSmoothing_exists_delta C σ hSmooth P i)

theorem arakelovSmoothingDelta_pos (i : P.frames) : 0 < arakelovSmoothingDelta C σ hSmooth P i :=
  (Classical.choose_spec (arakelovSmoothing_exists_delta C σ hSmooth P i)).1

theorem arakelovSmoothingDelta_subset (i : P.frames) :
    cthickening (arakelovSmoothingDelta C σ hSmooth P i) (arakelovSmoothingCore C σ hSmooth P i) ⊆
      (Φ i).target :=
  (Classical.choose_spec (arakelovSmoothing_exists_delta C σ hSmooth P i)).2

theorem arakelovSmoothing_exists_lower (i : P.frames) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ cthickening (arakelovSmoothingDelta C σ hSmooth P i)
      (arakelovSmoothingCore C σ hSmooth P i), m ≤ A.weight i.val z := by
  set M := cthickening (arakelovSmoothingDelta C σ hSmooth P i) (arakelovSmoothingCore C σ hSmooth P i)
  have hM : IsCompact M := (arakelovSmoothingCore_isCompact C σ hSmooth P i).cthickening
  have hMt := arakelovSmoothingDelta_subset C σ hSmooth P i
  rcases M.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, by simp [M, he]⟩
  · obtain ⟨z0, hz0, hmin⟩ := hM.exists_isMinOn hne ((A.smooth i.val).continuousOn.mono hMt)
    exact ⟨A.weight i.val z0, A.positive i.val z0 (hMt hz0), fun z hz => hmin hz⟩

/-- The lower bound of the density on the thickening. -/
def arakelovSmoothingLower (i : P.frames) : ℝ :=
  Classical.choose (arakelovSmoothing_exists_lower C σ hSmooth P A i)

theorem arakelovSmoothingLower_pos (i : P.frames) : 0 < arakelovSmoothingLower C σ hSmooth P A i :=
  (Classical.choose_spec (arakelovSmoothing_exists_lower C σ hSmooth P A i)).1

theorem arakelovSmoothingLower_le (i : P.frames) (z : ℂ)
    (hz : z ∈ cthickening (arakelovSmoothingDelta C σ hSmooth P i) (arakelovSmoothingCore C σ hSmooth P i)) :
    arakelovSmoothingLower C σ hSmooth P A i ≤ A.weight i.val z :=
  (Classical.choose_spec (arakelovSmoothing_exists_lower C σ hSmooth P A i)).2 z hz

/-- The chart profile: `(n+1)²/(π δ² A(z))` on the ball of radius `δ/(n+1)` around `z0`. -/
def arakelovSmoothingProfile (i : P.frames) (n : ℕ) (z0 : ℂ) : ℂ → ℝ :=
  (ball z0 (arakelovSmoothingDelta C σ hSmooth P i / ((n : ℝ) + 1))).indicator fun z =>
    ((n : ℝ) + 1) ^ 2 / (Real.pi * arakelovSmoothingDelta C σ hSmooth P i ^ 2) / A.weight i.val z

/-- **The kernels.** -/
def arakelovSmoothingKernel (n : ℕ) (p q : Pt) : ℝ :=
  (complexFibreBorelChartExtension C σ hSmooth O (arakelovSmoothingFrame C σ hSmooth P p).val
    (fun z => ((arakelovSmoothingProfile C σ hSmooth P A (arakelovSmoothingFrame C σ hSmooth P p) n
      ((Φ (arakelovSmoothingFrame C σ hSmooth P p)) p) z : ℝ) : ℂ)) q).re

/-- **The chart distance** `d(p, q)`. -/
def arakelovSmoothingDist (p q : Pt) : ℝ :=
  if q ∈ (Φ (arakelovSmoothingFrame C σ hSmooth P p)).source then
    ‖(Φ (arakelovSmoothingFrame C σ hSmooth P p)) q - (Φ (arakelovSmoothingFrame C σ hSmooth P p)) p‖ /
      arakelovSmoothingDelta C σ hSmooth P (arakelovSmoothingFrame C σ hSmooth P p)
  else 1

local notation "Fr[" p "]" => arakelovSmoothingFrame C σ hSmooth P p
local notation "δ[" i "]" => arakelovSmoothingDelta C σ hSmooth P i

theorem arakelovSmoothing_center_mem (p : Pt) :
    (Φ Fr[p]) p ∈ arakelovSmoothingCore C σ hSmooth P Fr[p] :=
  ⟨p, arakelovSmoothingFrame_mem C σ hSmooth P p, rfl⟩

theorem arakelovSmoothing_closedBall_subset (p : Pt) {r : ℝ} (hr : r ≤ δ[Fr[p]]) :
    closedBall ((Φ Fr[p]) p) r ⊆
      cthickening (δ[Fr[p]]) (arakelovSmoothingCore C σ hSmooth P Fr[p]) :=
  (closedBall_subset_closedBall hr).trans
    (closedBall_subset_cthickening (arakelovSmoothing_center_mem C σ hSmooth P p) _)

theorem arakelovSmoothing_radius_le (p : Pt) (n : ℕ) :
    δ[Fr[p]] / ((n : ℝ) + 1) ≤ δ[Fr[p]] :=
  div_le_self (arakelovSmoothingDelta_pos C σ hSmooth P _).le (by linarith [n.cast_nonneg (α := ℝ)])

theorem arakelovSmoothingKernel_apply (n : ℕ) (p q : Pt) :
    arakelovSmoothingKernel C σ hSmooth P A n p q =
      if q ∈ (Φ Fr[p]).source then
        arakelovSmoothingProfile C σ hSmooth P A Fr[p] n ((Φ Fr[p]) p) ((Φ Fr[p]) q)
      else 0 := by
  unfold arakelovSmoothingKernel
  split_ifs with hq
  · rw [complexFibreBorelChartExtension_apply C σ hSmooth O _ _ hq, Complex.ofReal_re]
  · rw [complexFibreBorelChartExtension_eq_zero C σ hSmooth O _ _ hq, Complex.zero_re]

/-- Values of the profile: on the ball it is `c / A(z)` with `A(z) ≥ m > 0`. -/
theorem arakelovSmoothingProfile_bounds (p : Pt) (n : ℕ) (z : ℂ) :
    0 ≤ arakelovSmoothingProfile C σ hSmooth P A Fr[p] n ((Φ Fr[p]) p) z ∧
      arakelovSmoothingProfile C σ hSmooth P A Fr[p] n ((Φ Fr[p]) p) z ≤
        ((n : ℝ) + 1) ^ 2 / (Real.pi * (δ[Fr[p]]) ^ 2) /
          arakelovSmoothingLower C σ hSmooth P A Fr[p] := by
  have hδ := arakelovSmoothingDelta_pos C σ hSmooth P Fr[p]
  have hm := arakelovSmoothingLower_pos C σ hSmooth P A Fr[p]
  have hc : 0 ≤ ((n : ℝ) + 1) ^ 2 / (Real.pi * (δ[Fr[p]]) ^ 2) := by positivity
  unfold arakelovSmoothingProfile
  by_cases hz : z ∈ ball ((Φ Fr[p]) p) (δ[Fr[p]] / ((n : ℝ) + 1))
  · rw [Set.indicator_of_mem hz]
    have hzM := arakelovSmoothing_closedBall_subset C σ hSmooth P p
      (arakelovSmoothing_radius_le C σ hSmooth P p n) (ball_subset_closedBall hz)
    have hA := arakelovSmoothingLower_le C σ hSmooth P A Fr[p] z hzM
    exact ⟨div_nonneg hc (hm.le.trans hA), div_le_div_of_nonneg_left hc hm hA⟩
  · rw [Set.indicator_of_notMem hz]
    exact ⟨le_rfl, div_nonneg hc hm.le⟩

/-- The uniform constant `B = Σ_i 1/(π δ_i² m_i)`. -/
def arakelovSmoothingBound : ℝ :=
  ∑ i : P.frames, 1 / (Real.pi * δ[i] ^ 2 * arakelovSmoothingLower C σ hSmooth P A i)

theorem arakelovSmoothingKernel_nonneg (n : ℕ) (p q : Pt) :
    0 ≤ arakelovSmoothingKernel C σ hSmooth P A n p q := by
  rw [arakelovSmoothingKernel_apply]
  split_ifs
  · exact (arakelovSmoothingProfile_bounds C σ hSmooth P A p n _).1
  · exact le_rfl

theorem arakelovSmoothingKernel_le (n : ℕ) (p q : Pt) :
    arakelovSmoothingKernel C σ hSmooth P A n p q ≤
      arakelovSmoothingBound C σ hSmooth P A * ((n : ℝ) + 1) ^ 2 := by
  have hterm : ∀ i : P.frames,
      0 ≤ 1 / (Real.pi * δ[i] ^ 2 * arakelovSmoothingLower C σ hSmooth P A i) := fun i => by
    have := arakelovSmoothingDelta_pos C σ hSmooth P i
    have := arakelovSmoothingLower_pos C σ hSmooth P A i
    positivity
  have hB : 1 / (Real.pi * (δ[Fr[p]]) ^ 2 * arakelovSmoothingLower C σ hSmooth P A Fr[p]) ≤
      arakelovSmoothingBound C σ hSmooth P A :=
    Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ _)
  have hn : 0 ≤ ((n : ℝ) + 1) ^ 2 := by positivity
  have hmain : ((n : ℝ) + 1) ^ 2 / (Real.pi * (δ[Fr[p]]) ^ 2) /
      arakelovSmoothingLower C σ hSmooth P A Fr[p] =
      1 / (Real.pi * (δ[Fr[p]]) ^ 2 * arakelovSmoothingLower C σ hSmooth P A Fr[p]) *
        ((n : ℝ) + 1) ^ 2 := by
    field_simp
  rw [arakelovSmoothingKernel_apply]
  split_ifs
  · calc _ ≤ _ := (arakelovSmoothingProfile_bounds C σ hSmooth P A p n _).2
      _ = _ := hmain
      _ ≤ _ := mul_le_mul_of_nonneg_right hB hn
  · exact mul_nonneg ((hterm Fr[p]).trans hB) hn

theorem arakelovSmoothingKernel_support (n : ℕ) (p q : Pt)
    (hd : 1 / ((n : ℝ) + 1) ≤ arakelovSmoothingDist C σ hSmooth P p q) :
    arakelovSmoothingKernel C σ hSmooth P A n p q = 0 := by
  rw [arakelovSmoothingKernel_apply]
  split_ifs with hq
  · unfold arakelovSmoothingDist at hd
    rw [if_pos hq] at hd
    have hδ := arakelovSmoothingDelta_pos C σ hSmooth P Fr[p]
    unfold arakelovSmoothingProfile
    apply Set.indicator_of_notMem
    rw [mem_ball, dist_eq_norm, not_lt]
    rw [le_div_iff₀ hδ] at hd
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have : 1 / ((n : ℝ) + 1) * δ[Fr[p]] * ((n : ℝ) + 1) = δ[Fr[p]] := by field_simp
    nlinarith [n.cast_nonneg (α := ℝ)]
  · rfl

theorem arakelovSmoothingProfile_continuousOn (p : Pt) (n : ℕ) :
    ContinuousOn (fun z => ((n : ℝ) + 1) ^ 2 / (Real.pi * δ[Fr[p]] ^ 2) / A.weight (Fr[p]).val z)
      (closedBall ((Φ Fr[p]) p) (δ[Fr[p]] / ((n : ℝ) + 1))) := by
  have hsub := (arakelovSmoothing_closedBall_subset C σ hSmooth P p
    (arakelovSmoothing_radius_le C σ hSmooth P p n)).trans
    (arakelovSmoothingDelta_subset C σ hSmooth P Fr[p])
  exact continuousOn_const.div ((A.smooth _).continuousOn.mono hsub)
    (fun z hz => (A.positive _ z (hsub hz)).ne')

theorem arakelovSmoothingProfile_measurable (p : Pt) (n : ℕ) :
    Measurable (arakelovSmoothingProfile C σ hSmooth P A Fr[p] n ((Φ Fr[p]) p)) := by
  have h := ContinuousOn.measurable_piecewise
    ((arakelovSmoothingProfile_continuousOn C σ hSmooth P A p n).mono ball_subset_closedBall)
    (continuousOn_const (c := (0 : ℝ))) (isOpen_ball (x := (Φ Fr[p]) p)
      (ε := δ[Fr[p]] / ((n : ℝ) + 1))).measurableSet
  convert h using 1

theorem arakelovSmoothingKernel_measurable (n : ℕ) (p : Pt) :
    Measurable (arakelovSmoothingKernel C σ hSmooth P A n p) :=
  Complex.measurable_re.comp (complexFibreBorelChartExtension_measurable C σ hSmooth O _ _
    (Complex.measurable_ofReal.comp (arakelovSmoothingProfile_measurable C σ hSmooth P A p n)))

theorem arakelovSmoothingKernel_mass (n : ℕ) (p : Pt) :
    (∫ q, arakelovSmoothingKernel C σ hSmooth P A n p q ∂μA) = 1 := by
  set j := Fr[p]
  set z0 := (Φ j) p
  set r := δ[j] / ((n : ℝ) + 1) with hr
  have hδ := arakelovSmoothingDelta_pos C σ hSmooth P j
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hr0 : 0 < r := div_pos hδ hn
  let g : ℂ → ℂ := fun z => ((arakelovSmoothingProfile C σ hSmooth P A j n z0 z : ℝ) : ℂ)
  have hgm : Measurable g :=
    Complex.measurable_ofReal.comp (arakelovSmoothingProfile_measurable C σ hSmooth P A p n)
  have hS : IsCompact (closedBall z0 r) := isCompact_closedBall z0 r
  have hSt : closedBall z0 r ⊆ (Φ j).target :=
    (arakelovSmoothing_closedBall_subset C σ hSmooth P p
      (arakelovSmoothing_radius_le C σ hSmooth P p n)).trans
      (arakelovSmoothingDelta_subset C σ hSmooth P j)
  have hgz : ∀ z, z ∉ closedBall z0 r → g z = 0 := by
    intro z hz
    simp only [g, arakelovSmoothingProfile]
    rw [Set.indicator_of_notMem (fun h => hz (ball_subset_closedBall h)), Complex.ofReal_zero]
  have hgi : Integrable g := by
    have h1 : IntegrableOn (fun z => ((((n : ℝ) + 1) ^ 2 / (Real.pi * δ[j] ^ 2) /
        A.weight j.val z : ℝ) : ℂ)) (closedBall z0 r) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (arakelovSmoothingProfile_continuousOn C σ hSmooth P A p n)).integrableOn_compact hS
    have h2 := (integrable_indicator_iff measurableSet_ball).mpr (h1.mono_set ball_subset_closedBall)
    refine h2.congr (Eventually.of_forall fun z => ?_)
    simp only [g, arakelovSmoothingProfile]
    by_cases hzb : z ∈ ball z0 r
    · rw [Set.indicator_of_mem hzb, Set.indicator_of_mem hzb]
    · rw [Set.indicator_of_notMem hzb, Set.indicator_of_notMem hzb, Complex.ofReal_zero]
  have hint := complexFibreBorelChartExtension_integrable C σ hSmooth O P A j.val g hgm hgi
    (closedBall z0 r) hS hSt hgz
  have hval := complexFibreBorelChartExtension_integral C σ hSmooth O P A j.val g hgm hgi
    (closedBall z0 r) hS hSt hgz
  have hre : (∫ q, arakelovSmoothingKernel C σ hSmooth P A n p q ∂μA) =
      (∫ q, complexFibreBorelChartExtension C σ hSmooth O j.val g q ∂μA).re := by
    change (∫ q, Complex.reCLM (complexFibreBorelChartExtension C σ hSmooth O j.val g q) ∂μA) = _
    rw [ContinuousLinearMap.integral_comp_comm _ hint]
    rfl
  rw [hre, hval]
  have hpt : (fun z => (A.weight j.val z : ℂ) * g z) =
      (ball z0 r).indicator (fun _ => ((((n : ℝ) + 1) ^ 2 / (Real.pi * δ[j] ^ 2) : ℝ) : ℂ)) := by
    funext z
    simp only [g, arakelovSmoothingProfile]
    by_cases hzb : z ∈ ball z0 r
    · rw [Set.indicator_of_mem hzb, Set.indicator_of_mem hzb]
      have hA : (A.weight j.val z : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (A.positive _ z (hSt (ball_subset_closedBall hzb))).ne'
      have hδc : ((δ[j] : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp
    · rw [Set.indicator_of_notMem hzb, Set.indicator_of_notMem hzb, Complex.ofReal_zero, mul_zero]
  rw [hpt, integral_indicator_const _ measurableSet_ball, Measure.real, Complex.volume_ball]
  simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr0.le, ENNReal.coe_toReal,
    NNReal.coe_real_pi, hr]
  field_simp

/-- The chart-distance balls form a neighbourhood basis. -/
theorem arakelovSmoothingDist_nhds_basis (p : Pt) :
    (𝓝 p).HasBasis (fun ρ : ℝ => 0 < ρ) (fun ρ => {q | arakelovSmoothingDist C σ hSmooth P p q < ρ}) := by
  have hδ := arakelovSmoothingDelta_pos C σ hSmooth P Fr[p]
  have hp : p ∈ (Φ Fr[p]).source := P.support Fr[p] (arakelovSmoothingFrame_mem C σ hSmooth P p)
  refine ⟨fun t => ⟨fun ht => ?_, fun ⟨ρ, hρ, hsub⟩ => ?_⟩⟩
  · -- small balls lie in `t`
    have hc : Tendsto (Φ Fr[p]).symm (𝓝 ((Φ Fr[p]) p)) (𝓝 p) := by
      have := ((Φ Fr[p]).continuousAt_symm ((Φ Fr[p]).map_source hp)).tendsto
      rwa [(Φ Fr[p]).left_inv hp] at this
    have h1 : (Φ Fr[p]).symm ⁻¹' t ∈ 𝓝 ((Φ Fr[p]) p) := hc ht
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h1
    refine ⟨min (ε / δ[Fr[p]]) 1, lt_min (div_pos hε hδ) one_pos, fun q hq => ?_⟩
    simp only [Set.mem_setOf_eq, arakelovSmoothingDist] at hq
    split_ifs at hq with hqs
    · have hlt : ‖(Φ Fr[p]) q - (Φ Fr[p]) p‖ < ε := by
        have := hq.trans_le (min_le_left _ _)
        rwa [div_lt_div_iff_of_pos_right hδ] at this
      have hm : (Φ Fr[p]) q ∈ ball ((Φ Fr[p]) p) ε := by rwa [mem_ball, dist_eq_norm]
      have := hball hm
      simp only [Set.mem_preimage, (Φ Fr[p]).left_inv hqs] at this
      exact this
    · exact absurd (hq.trans_le (min_le_right _ _)) (lt_irrefl _)
  · -- `{d < ρ}` contains an open neighbourhood
    apply Filter.mem_of_superset _ hsub
    have hW : (Φ Fr[p]).source ∩ (Φ Fr[p]) ⁻¹' ball ((Φ Fr[p]) p) (min ρ 1 * δ[Fr[p]]) ∈ 𝓝 p :=
      ((Φ Fr[p]).continuousOn.isOpen_inter_preimage (Φ Fr[p]).open_source isOpen_ball).mem_nhds
        ⟨hp, mem_ball_self (mul_pos (lt_min hρ one_pos) hδ)⟩
    refine Filter.mem_of_superset hW fun q ⟨hqs, hqb⟩ => ?_
    simp only [Set.mem_setOf_eq, arakelovSmoothingDist, if_pos hqs]
    rw [Set.mem_preimage, mem_ball, dist_eq_norm] at hqb
    rw [div_lt_iff₀ hδ]
    calc ‖(Φ Fr[p]) q - (Φ Fr[p]) p‖ < min ρ 1 * δ[Fr[p]] := hqb
      _ ≤ ρ * δ[Fr[p]] := mul_le_mul_of_nonneg_right (min_le_left _ _) hδ.le

/-- **The smoothing kernel family**, satisfying Faltings' a)–d). -/
def arakelovSmoothingKernels : ArakelovSmoothingKernelFamily C σ hSmooth P A where
  d := arakelovSmoothingDist C σ hSmooth P
  nhds_basis := arakelovSmoothingDist_nhds_basis C σ hSmooth P
  bound := arakelovSmoothingBound C σ hSmooth P A
  kernel := arakelovSmoothingKernel C σ hSmooth P A
  measurable := arakelovSmoothingKernel_measurable C σ hSmooth P A
  nonneg := arakelovSmoothingKernel_nonneg C σ hSmooth P A
  mass := arakelovSmoothingKernel_mass C σ hSmooth P A
  support := arakelovSmoothingKernel_support C σ hSmooth P A
  sup_le := arakelovSmoothingKernel_le C σ hSmooth P A

/-- **Named Prop (NOT proved): joint regularity of the Green function on `X_σ × X_σ`.** This is
the input the Claim of p. 400 needs and the HEAD construction does not provide (the regular part
`R_q` is chosen separately for each pole `q`):
* `log G_A` is jointly continuous off the diagonal;
* near every point `p`, in the canonical chart `z_p`, `log G_A(x, y) = log |z_p(x) - z_p(y)| + h(x, y)`
  with `h` jointly continuous on `U × U`.
`ArakelovSmoothingClaim` (p. 400) for `arakelovSmoothingKernels` is the remaining open step; its
proof reduces, through this Prop, to the proved local inequality `arakelovLogConvolution_lower`. -/
def ArakelovGreenJointRegularity (hConnected : PreconnectedSpace Pt) : Prop :=
  ContinuousOn (fun x : Pt × Pt =>
      Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected x.1 x.2))
    {x : Pt × Pt | x.1 ≠ x.2} ∧
  ∀ p : Pt, ∃ U ∈ 𝓝 p, U ⊆ (arakelovGreenPoleChart C σ hSmooth p).source ∧
    ∃ h : Pt × Pt → ℝ, ContinuousOn h (U ×ˢ U) ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected x y) =
        Real.log ‖arakelovGreenPoleChart C σ hSmooth p x - arakelovGreenPoleChart C σ hSmooth p y‖ +
          h (x, y)

end Surface
end ArithCoh.Faltings.RiemannRochConstruction
