module

public import RequestProject.Archimedean.ComplexFibreAnalyticRRResidue

/-!
# Stokes on `X_σ` for smooth `(1,0)`-forms (genus-zero analytic Riemann–Roch, step 1)

For a family `β` of chart coefficients that is smooth on every chart target and transforms
like a `(1,0)`-form (`β_j = (β_k ∘ T) · T'`), the `(1,1)`-density `∂̄β` integrates to zero
against the canonical finite partition of unity:

`rrg0_stokes : Σ_k ∫ ρ_k · ∂̄β_k = 0`.

Proof: split `β = Σ_m ρ_m β`; each piece is a density supported in the chart `m`, so its
partition integral collapses to one chart integral (`complexFibreSupportedDensity_partition_integral`),
which is `∫ ∂̄(ρ_m β_m) = 0` by integration by parts in the plane.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}


local instance rrg0StokesPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-! ### Plane lemmas -/

/-- `∂̄` of a smooth function on an open set is continuous there. -/
theorem rrg0_localDbar_continuousOn {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) : ContinuousOn (localDbar g) U := by
  have h := hg.continuousOn_fderiv_of_isOpen hU (by simp)
  exact (dbarCoefficient.continuous.comp_continuousOn h)

/-- Integration by parts in the plane: `∫ ∂̄G = 0` for smooth compactly supported `G`. -/
theorem rrg0_integral_localDbar_eq_zero {G : ℂ → ℂ} (hG : ContDiff ℝ ∞ G)
    (hc : HasCompactSupport G) : (∫ z, localDbar G z) = 0 := by
  have hint : ∀ v : ℂ, Integrable (fun z => fderiv ℝ G z v) := fun v =>
    ((contDiff_infty_iff_fderiv.mp hG).2.continuous.clm_apply
      continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have hzero : ∀ v : ℂ, (∫ z, fderiv ℝ G z v) = 0 := by
    intro v
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun _ : ℂ => (1 : ℂ)) (g := G) (v := v)
      (by simp)
      (by simpa only [one_mul] using hint v)
      (by simpa only [one_mul] using hG.continuous.integrable_of_hasCompactSupport hc)
      (differentiable_const (1 : ℂ)) (contDiff_infty_iff_fderiv.mp hG).1
    simpa using h
  have heq : localDbar G = fun z =>
      (2 : ℂ)⁻¹ * fderiv ℝ G z 1 + ((2 : ℂ)⁻¹ * Complex.I) * fderiv ℝ G z Complex.I := by
    funext z
    simp only [localDbar, dbarCoefficient_apply]
    ring
  rw [heq, integral_add ((hint 1).const_mul _) ((hint Complex.I).const_mul _)]
  simp only [integral_const_mul, hzero, mul_zero, add_zero]

/-! ### Partition weights -/

/-- The partition weight `m`, read in the chart `k`, as a complex function. -/
def rrg0Weight (m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) (k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (z : ℂ) : ℂ :=
  ((complexFibreCanonicalUnitPartition C σ hSmooth).weight m ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm z) : ℂ)

theorem rrg0Weight_contDiffOn (m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) (k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) :
    ContDiffOn ℝ ∞ (rrg0Weight m k) (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).target :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn ((complexFibreCanonicalUnitPartition C σ hSmooth).smooth m k))

theorem rrg0Weight_sum (k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (z : ℂ) : ∑ m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames, rrg0Weight m k z = 1 := by
  simp only [rrg0Weight]
  rw [← Complex.ofReal_sum, (complexFibreCanonicalUnitPartition C σ hSmooth).sum_one, Complex.ofReal_one]

/-- The partition weight vanishes near a point outside the chart source. -/
theorem rrg0Weight_eventually_zero (m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) {k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).target)
    (hs : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm z ∉ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).source) :
    ∀ᶠ w in 𝓝 z, rrg0Weight m k w = 0 := by
  have hnot : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm z ∉ tsupport ((complexFibreCanonicalUnitPartition C σ hSmooth).weight m) := fun h => hs ((complexFibreCanonicalUnitPartition C σ hSmooth).support m h)
  have hev := (notMem_tsupport_iff_eventuallyEq.mp hnot)
  filter_upwards [((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).continuousAt_symm hz).eventually hev] with w hw
  simp only [rrg0Weight]
  rw [show (complexFibreCanonicalUnitPartition C σ hSmooth).weight m ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm w) = 0 from hw]
  simp

/-- The chart weight is complex-valued `rrg0Weight` on the target. -/
theorem rrg0_chartWeight_eq (m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).target) :
    ((complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) m z : ℝ) : ℂ) = rrg0Weight m m.val z := by
  rw [complexFibrePartitionChartWeight_apply C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) m hz]
  rfl

/-- The chart weight vanishes near every point outside the chart target. -/
theorem rrg0_chartWeight_eventually_zero (m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) {z : ℂ}
    (hz : z ∉ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).target) :
    ∀ᶠ w in 𝓝 z, complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) m w = 0 := by
  have hnot : z ∉ tsupport (complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) m) := fun h =>
    hz (complexFibrePartitionChartCompact_subset C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) m
      (complexFibrePartitionChartWeight_tsupport C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) m h))
  exact notMem_tsupport_iff_eventuallyEq.mp hnot

/-- A function continuous on the target, times the chart weight, is integrable. -/
theorem rrg0_integrable_chartWeight_mul (m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) {F : ℂ → ℂ}
    (hF : ContinuousOn F (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).target) :
    Integrable (fun z => ((complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) m z : ℝ) : ℂ) * F z) := by
  have hcw : Continuous (fun z => ((complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) m z : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (complexFibrePartitionChartWeight_contDiff C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) m).continuous
  have hcont : Continuous (fun z =>
      ((complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) m z : ℝ) : ℂ) * F z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).target
    · exact hcw.continuousAt.mul (hF.continuousAt ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).open_target.mem_nhds hz))
    · apply continuousAt_const (y := (0 : ℂ)) |>.congr
      filter_upwards [rrg0_chartWeight_eventually_zero m hz] with w hw
      rw [hw]
      simp
  have hcs : HasCompactSupport (fun z =>
      ((complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) m z : ℝ) : ℂ) * F z) := by
    have h0 : HasCompactSupport
        (fun z => ((complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) m z : ℝ) : ℂ)) :=
      (complexFibrePartitionChartWeight_hasCompactSupport C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) m).comp_left
        Complex.ofReal_zero
    exact h0.mul_right
  exact hcont.integrable_of_hasCompactSupport hcs

/-! ### Stokes -/

section Stokes

variable (β : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf) → ℂ → ℂ)
  (hβs : ∀ j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf),
    ContDiffOn ℝ ∞ (β j)
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target)
  (hβt : ∀ (j k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (z : ℂ), z ∈ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
      j).symm.trans (complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) k)).source →
    β j z = β k (((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
      j).symm.trans (complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) k)) z) *
      deriv ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
        j).symm.trans (complexFibreLineFrameChart C σ hSmooth
          (SheafOfModules.unit C.X.ringCatSheaf) k)) z)

/-- The piece `ρ_m β` of `β`, in the chart `k`. -/
def rrg0Piece (m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) (k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (z : ℂ) : ℂ := rrg0Weight m k z * β k z

open Classical in
/-- The density `∂̄(ρ_m β)`, in the chart `k`, zero outside the target. -/
def rrg0PieceDensity (m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) (k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (z : ℂ) : ℂ :=
  if z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).target then localDbar (rrg0Piece β m k) z else 0

include hβs in
theorem rrg0Piece_contDiffOn (m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) (k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) :
    ContDiffOn ℝ ∞ (rrg0Piece β m k) (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).target :=
  (rrg0Weight_contDiffOn m k).mul (hβs k)

include hβs in
theorem rrg0Piece_differentiableAt (m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) {k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).target) :
    DifferentiableAt ℝ (rrg0Piece β m k) z :=
  ((rrg0Piece_contDiffOn β hβs m k).contDiffAt ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).open_target.mem_nhds hz)).differentiableAt
    (by simp)

include hβs in
theorem rrg0PieceDensity_continuousOn (m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) (k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) :
    ContinuousOn (rrg0PieceDensity β m k) (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).target := by
  classical
  refine (rrg0_localDbar_continuousOn (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).open_target (rrg0Piece_contDiffOn β hβs m k)).congr ?_
  intro z hz
  simp only [rrg0PieceDensity, if_pos hz]

include hβs in
/-- `∂̄β = Σ_m ∂̄(ρ_m β)` on the target. -/
theorem rrg0_localDbar_eq_sum {k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).target) :
    localDbar (β k) z = ∑ m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames, rrg0PieceDensity β m k z := by
  classical
  have hfun : β k = fun w => ∑ m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames, rrg0Piece β m k w := by
    funext w
    simp only [rrg0Piece]
    rw [← Finset.sum_mul, rrg0Weight_sum, one_mul]
  have hd : ∀ m ∈ (Finset.univ : Finset (complexFibreCanonicalUnitPartition C σ hSmooth).frames), DifferentiableAt ℝ (rrg0Piece β m k) z :=
    fun m _ => rrg0Piece_differentiableAt β hβs m hz
  conv_lhs => rw [hfun]
  unfold localDbar
  rw [fderiv_fun_sum hd, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [rrg0PieceDensity, if_pos hz, localDbar]

include hβs hβt in
/-- The piece density transforms as a `(1,1)`-density. -/
theorem rrg0PieceDensity_transport (m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) {k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val)).source) :
    rrg0PieceDensity β m k z =
      (Complex.normSq (deriv ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val)) z) : ℂ) *
        rrg0PieceDensity β m m.val (((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val)) z) := by
  classical
  set T := (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val) with hTdef
  have hzk : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).target := hz.1
  have hTz : T z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).target := (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).map_source hz.2
  have heq : rrg0Piece β m k =ᶠ[𝓝 z] fun w => rrg0Piece β m m.val (T w) * deriv T w := by
    filter_upwards [T.open_source.mem_nhds hz] with w hw
    have hinv : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).symm (T w) = (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm w := (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).left_inv hw.2
    simp only [rrg0Piece, rrg0Weight]
    rw [hβt k m.val w hw]
    change _ = ((complexFibreCanonicalUnitPartition C σ hSmooth).weight m ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).symm (T w)) : ℂ) * β m.val (T w) * deriv T w
    rw [hinv]
    ring
  have hTd := complexFibreFrameTransition_hasDerivAt C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k m.val hz
  have hT'an := (complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k m.val).deriv
    z hz
  have hcomp : DifferentiableAt ℝ (fun w => rrg0Piece β m m.val (T w)) z :=
    ((rrg0Piece_differentiableAt β hβs m hTz).comp z
      (hTd.differentiableAt.restrictScalars (𝕜 := ℝ)))
  rw [rrg0PieceDensity, if_pos hzk, rrg0PieceDensity, if_pos hTz,
    complexFibreRR_localDbar_congr heq,
    localDbar_mul_of_hasDerivAt hcomp hT'an.differentiableAt.hasDerivAt]
  have hc := localDbar_comp_of_hasDerivAt (f := rrg0Piece β m m.val)
    (rrg0Piece_differentiableAt β hβs m hTz) hTd
  change localDbar (rrg0Piece β m m.val ∘ T) z * deriv T z = _
  rw [hc, Complex.normSq_eq_conj_mul_self]
  simp only [Complex.star_def]
  ring

theorem rrg0PieceDensity_receiving (m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) {k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).target)
    (hs : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm z ∉ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).source) : rrg0PieceDensity β m k z = 0 := by
  classical
  rw [rrg0PieceDensity, if_pos hz]
  apply complexFibreRR_localDbar_eventually_zero_of_eventuallyEq
  filter_upwards [rrg0Weight_eventually_zero m hz hs] with w hw
  simp only [rrg0Piece, hw, zero_mul]

include hβs in
/-- The chart-`m` integral of the piece density vanishes (plane Stokes). -/
theorem rrg0PieceDensity_integral_self (m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) :
    (∫ z, rrg0PieceDensity β m m.val z) = 0 := by
  classical
  set G : ℂ → ℂ := fun z =>
    ((complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) m z : ℝ) : ℂ) * β m.val z
  have hGloc : ∀ z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).target, G =ᶠ[𝓝 z] rrg0Piece β m m.val := by
    intro z hz
    filter_upwards [(complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).open_target.mem_nhds hz] with w hw
    simp only [G, rrg0Piece, rrg0_chartWeight_eq m hw]
  have hGzero : ∀ z ∉ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).target, G =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
    intro z hz
    filter_upwards [rrg0_chartWeight_eventually_zero m hz] with w hw
    simp only [G, hw, Complex.ofReal_zero, zero_mul]
  have hGs : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).target
    · exact ((rrg0Piece_contDiffOn β hβs m m.val).contDiffAt
        ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).open_target.mem_nhds hz)).congr_of_eventuallyEq (hGloc z hz)
    · exact contDiffAt_const.congr_of_eventuallyEq (hGzero z hz)
  have hGc : HasCompactSupport G := by
    have h0 : HasCompactSupport
        (fun z => ((complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) m z : ℝ) : ℂ)) :=
      (complexFibrePartitionChartWeight_hasCompactSupport C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) m).comp_left
        Complex.ofReal_zero
    exact h0.mul_right
  have heq : rrg0PieceDensity β m m.val = localDbar G := by
    funext z
    by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) m.val).target
    · rw [rrg0PieceDensity, if_pos hz, complexFibreRR_localDbar_congr (hGloc z hz)]
    · rw [rrg0PieceDensity, if_neg hz,
        complexFibreRR_localDbar_eventually_zero_of_eventuallyEq (hGzero z hz)]
  rw [heq]
  exact rrg0_integral_localDbar_eq_zero hGs hGc

include hβs hβt in
/-- **Stokes on `X_σ`.** For a smooth `(1,0)`-form `β`, `Σ_k ∫ ρ_k ∂̄β_k = 0`. -/
theorem rrg0_stokes :
    ∑ k : (complexFibreCanonicalUnitPartition C σ hSmooth).frames, ∫ z, ((complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) k z : ℝ) : ℂ) *
      localDbar (β k.val) z = 0 := by
  classical
  have hpt : ∀ k : (complexFibreCanonicalUnitPartition C σ hSmooth).frames, (fun z =>
      ((complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) k z : ℝ) : ℂ) * localDbar (β k.val) z) =
      fun z => ∑ m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames,
        ((complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) k z : ℝ) : ℂ) *
          rrg0PieceDensity β m k.val z := by
    intro k
    funext z
    rw [← Finset.mul_sum]
    by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k.val).target
    · rw [rrg0_localDbar_eq_sum β hβs hz]
    · rw [(rrg0_chartWeight_eventually_zero k hz).self_of_nhds]
      simp
  have hint : ∀ (k m : (complexFibreCanonicalUnitPartition C σ hSmooth).frames), Integrable (fun z =>
      ((complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) k z : ℝ) : ℂ) *
        rrg0PieceDensity β m k.val z) :=
    fun k m => rrg0_integrable_chartWeight_mul k (rrg0PieceDensity_continuousOn β hβs m k.val)
  simp_rw [hpt]
  rw [Finset.sum_congr rfl fun k _ => integral_finset_sum _ fun m _ => hint k m,
    Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [complexFibreSupportedDensity_partition_integral C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) m.val
    (rrg0PieceDensity β m)
    (fun k z hz => by simp only [rrg0PieceDensity, if_neg hz])
    (fun k z hz hs => rrg0PieceDensity_receiving β m hz hs)
    (fun k z hz => rrg0PieceDensity_transport β hβs hβt m hz)
    (fun k => hint k m)]
  exact rrg0PieceDensity_integral_self β hβs m

end Stokes

end ArithCoh.Archimedean
