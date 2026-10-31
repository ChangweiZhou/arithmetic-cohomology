module

public import RequestProject.Archimedean.ComplexFibreMittagLefflerCore
public import RequestProject.Archimedean.ComplexFibreIntegratedDbarSmoothRegularity
public import RequestProject.Archimedean.ComplexFibreComplementaryHolomorphicSections
public import RequestProject.Archimedean.ComplexFibreLineOneFromFrame
public import RequestProject.Archimedean.ComplexFibreSupportedDensityPartition
public import RequestProject.Archimedean.ComplexFibreGlobalChartTestFormPairing
public import RequestProject.Archimedean.ComplexFibreCanonicalUnitPartition

/-!
# MDol (1a): Dolbeault solvability for a chart-supported (0,1)-form on `X_σ`

* `complexFibreMLChartForm`: a smooth, compactly supported coefficient `ξ` in one frame
  chart `i` defines an actual global smooth (0,1)-form on `X_σ` (zero away from the
  physical support), whose coefficient in the chart `i` is exactly `ξ`.
* `complexFibreMLChartForm_exists_dbar_primitive`: **Dolbeault solvability.** If
  `∫ t_i ξ = 0` for every complementary holomorphic section `t` (equivalently every
  holomorphic one-form), then this form is `∂̄ s` for an actual global smooth section `s`.

The proof uses only built theory: the single-chart collapse of partition integrals, the
harmonic-to-complementary map (the conjugate of a harmonic (0,1)-form is holomorphic),
closed range of the global `∂̄` graph (so `range = (range)ᗮᗮ`), and smooth regularity of
weak primitives of smooth forms.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance mittagLefflerFormPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-! ### A global (0,1)-form from one compactly supported chart coefficient -/

section ChartForm

variable (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (ξ : ℂ → ℂ)

/-- The physical support of the chart coefficient. -/
def complexFibreMLFormCompact : Set (ComplexRationalPoint C σ) := (φ i).symm '' tsupport ξ

theorem complexFibreMLFormCompact_isCompact (hξc : HasCompactSupport ξ)
    (hξs : tsupport ξ ⊆ (φ i).target) :
    IsCompact (complexFibreMLFormCompact C σ hSmooth i ξ) :=
  hξc.image_of_continuousOn ((φ i).continuousOn_symm.mono hξs)

theorem complexFibreMLFormCompact_subset (hξs : tsupport ξ ⊆ (φ i).target) :
    complexFibreMLFormCompact C σ hSmooth i ξ ⊆ (φ i).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (φ i).map_target (hξs hz)

open Classical in
/-- The transported coefficient in the chart `j`, zero outside the physical chart `i`. -/
def complexFibreMLFormCoeff (j : I) (z : ℂ) : ℂ :=
  if (φ j).symm z ∈ (φ i).source then
    complexFibreFormFrameCoefficient C σ hSmooth O j i z * ξ ((φ i) ((φ j).symm z))
  else 0

theorem complexFibreMLFormCoeff_of_not_mem (j : I) (z : ℂ)
    (hz : (φ j).symm z ∉ complexFibreMLFormCompact C σ hSmooth i ξ) :
    complexFibreMLFormCoeff C σ hSmooth i ξ j z = 0 := by
  by_cases hp : (φ j).symm z ∈ (φ i).source
  · have ht : ξ ((φ i) ((φ j).symm z)) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      exact hz ⟨_, hs, (φ i).left_inv hp⟩
    rw [complexFibreMLFormCoeff, if_pos hp, ht, mul_zero]
  · rw [complexFibreMLFormCoeff, if_neg hp]

theorem complexFibreMLFormCoeff_of_not_source (j : I) (z : ℂ)
    (hz : (φ j).symm z ∉ (φ i).source) :
    complexFibreMLFormCoeff C σ hSmooth i ξ j z = 0 := by
  rw [complexFibreMLFormCoeff, if_neg hz]

theorem complexFibreMLFormCoeff_self {z : ℂ} (hz : z ∈ (φ i).target) :
    complexFibreMLFormCoeff C σ hSmooth i ξ i z = ξ z := by
  rw [complexFibreMLFormCoeff, if_pos ((φ i).map_target hz),
    complexFibreFormFrameCoefficient_self C σ hSmooth O i hz, (φ i).right_inv hz, one_mul]

theorem complexFibreMLFormCoeff_contDiffOn (hξ : ContDiff ℝ ∞ ξ) (hξc : HasCompactSupport ξ)
    (hξs : tsupport ξ ⊆ (φ i).target) (j : I) :
    ContDiffOn ℝ ∞ (complexFibreMLFormCoeff C σ hSmooth i ξ j) (φ j).target := by
  letI := complexRationalPoint_t2Space C σ
  intro z hz
  by_cases hp : (φ j).symm z ∈ complexFibreMLFormCompact C σ hSmooth i ξ
  · have hi := complexFibreMLFormCompact_subset C σ hSmooth i ξ hξs hp
    have hzi : z ∈ ((φ j).symm.trans (φ i)).source := ⟨hz, hi⟩
    have hb : ContDiffAt ℝ ∞ (complexFibreFormFrameCoefficient C σ hSmooth O j i) z :=
      (complexFibreFormFrameCoefficient_contDiffOn C σ hSmooth O j i).contDiffAt
        (((φ j).symm.trans (φ i)).open_source.mem_nhds hzi)
    have hT : ContDiffAt ℝ ∞ ((φ j).symm.trans (φ i) : ℂ → ℂ) z :=
      (((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O j i)
        z hzi).restrictScalars (𝕜 := ℝ)).contDiffAt
    apply ContDiffAt.contDiffWithinAt
    apply (hb.mul (hξ.contDiffAt.comp z hT)).congr_of_eventuallyEq
    filter_upwards [((φ j).symm.trans (φ i)).open_source.mem_nhds hzi] with w hw
    exact if_pos hw.2
  · have hclosed := (complexFibreMLFormCompact_isCompact C σ hSmooth i ξ hξc hξs).isClosed
    have hnbhd : ∀ᶠ y in 𝓝 ((φ j).symm z), y ∉ complexFibreMLFormCompact C σ hSmooth i ξ :=
      hclosed.isOpen_compl.mem_nhds hp
    have hpull := ((φ j).continuousAt_symm hz).eventually hnbhd
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    exact hpull.mono (fun w hw => complexFibreMLFormCoeff_of_not_mem C σ hSmooth i ξ j w hw)

theorem complexFibreMLFormCoeff_transition (j k : I) {z : ℂ}
    (hjk : z ∈ ((φ j).symm.trans (φ k)).source) :
    complexFibreMLFormCoeff C σ hSmooth i ξ j z =
      complexFibreFormFrameCoefficient C σ hSmooth O j k z *
        complexFibreMLFormCoeff C σ hSmooth i ξ k (((φ j).symm.trans (φ k)) z) := by
  have hkinv : (φ k).symm (((φ j).symm.trans (φ k)) z) = (φ j).symm z :=
    (φ k).left_inv hjk.2
  by_cases hi : (φ j).symm z ∈ (φ i).source
  · have hc := complexFibreFormFrameCoefficient_comp_transport C σ hSmooth O j k i hjk hi
    rw [complexFibreMLFormCoeff, complexFibreMLFormCoeff, hkinv, if_pos hi, if_pos hi,
      ← mul_assoc, hc]
  · rw [complexFibreMLFormCoeff, complexFibreMLFormCoeff, hkinv, if_neg hi, if_neg hi,
      mul_zero]

variable (hξ : ContDiff ℝ ∞ ξ) (hξc : HasCompactSupport ξ)
  (hξs : tsupport ξ ⊆ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).target)

/-- **The global smooth (0,1)-form with chart coefficient `ξ` in the chart `i`.** -/
def complexFibreMLChartForm : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth O ⊤ := by
  let F := complexFibreMLFormCoeff C σ hSmooth i ξ
  refine ⟨fun j z => form01 (F j z.val), ?_, ?_, ?_⟩
  · intro j
    refine ⟨fun z => form01 (F j z), ?_, fun _ => rfl⟩
    exact ((complexFibreMLFormCoeff_contDiffOn C σ hSmooth i ξ hξ hξc hξs j).mono
      (fun _ hz => hz.1)).smul contDiffOn_const
  · intro j z a v
    change F j z.val * star (a * v) = star a * (F j z.val * star v)
    rw [star_mul']
    ring
  · intro j k z hz
    have hjk : z ∈ ((φ j).symm.trans (φ k)).source := ⟨hz.1.1, hz.2.1⟩
    have hFk := complexFibreMLFormCoeff_transition C σ hSmooth i ξ j k hjk
    ext v
    change F j z * star v =
      complexFibreLineFrameCoefficient C σ hSmooth O j k z *
        (F k (((φ j).symm.trans (φ k)) z) *
          star ((fderiv ℝ ((φ j).symm.trans (φ k)) z) v))
    rw [(complexFibreFrameTransition_hasDerivAt C σ hSmooth O j k hjk).complexToReal_fderiv.fderiv]
    change F j z * star v =
      complexFibreLineFrameCoefficient C σ hSmooth O j k z *
        (F k (((φ j).symm.trans (φ k)) z) *
          star (deriv ((φ j).symm.trans (φ k)) z * v))
    rw [show F j z = _ from hFk]
    simp only [complexFibreFormFrameCoefficient, star_mul']
    ring

open Classical in
theorem complexFibreMLChartForm_coefficient (j : I) (z : ℂ) :
    complexFibreOriginalFormCoefficient C σ hSmooth O
        (complexFibreMLChartForm C σ hSmooth i ξ hξ hξc hξs) j z =
      if z ∈ (φ j).target then complexFibreMLFormCoeff C σ hSmooth i ξ j z else 0 := by
  classical
  by_cases hz : z ∈ (φ j).target
  · rw [complexFibreOriginalFormCoefficient, dif_pos hz, if_pos hz]
    change complexFibreMLFormCoeff C σ hSmooth i ξ j z * star (1 : ℂ) = _
    rw [star_one, mul_one]
  · rw [complexFibreOriginalFormCoefficient, dif_neg hz, if_neg hz]

theorem complexFibreMLChartForm_coefficient_self (z : ℂ) :
    complexFibreOriginalFormCoefficient C σ hSmooth O
        (complexFibreMLChartForm C σ hSmooth i ξ hξ hξc hξs) i z = ξ z := by
  rw [complexFibreMLChartForm_coefficient]
  split_ifs with hz
  · exact complexFibreMLFormCoeff_self C σ hSmooth i ξ hz
  · exact (image_eq_zero_of_notMem_tsupport (fun h => hz (hξs h))).symm

end ChartForm

/-! ### Dolbeault solvability -/

section Solve

local notation "P₀" => complexFibreCanonicalUnitPartition C σ hSmooth
local notation "A₀" => complexFibreSmoothAreaDensity C σ hSmooth O
  (complexFibreUnitLine_locallyRankOne C)
local notation "H₀" => complexFibreCanonicalUnitMetric C σ hSmooth

variable (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (ξ : ℂ → ℂ) (hξ : ContDiff ℝ ∞ ξ) (hξc : HasCompactSupport ξ)
  (hξs : tsupport ξ ⊆ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).target)

/-- The integrated pairing of any smooth (0,1)-form `β` with the chart form collapses to
one chart integral, when `t` is the metric conjugate of `β`. -/
theorem complexFibreMLChartForm_pairing
    (β : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth O ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth O)
    (ht : ∀ j z, t.val j z = ((H₀).weight j z : ℂ) *
      conj (complexFibreOriginalFormCoefficient C σ hSmooth O β j z)) :
    complexFibreIntegratedFormPairing C σ hSmooth O P₀ H₀ β
        (complexFibreMLChartForm C σ hSmooth i ξ hξ hξc hξs) =
      ∫ z, t.val i z * ξ z := by
  let E : I → ℂ → ℂ := fun j z => t.val j z * complexFibreOriginalFormCoefficient C σ hSmooth O
    (complexFibreMLChartForm C σ hSmooth i ξ hξ hξc hξs) j z
  have hd : ∀ (j : (P₀).frames) (z : ℂ),
      complexFibreSupportedFormPairingDensity C σ hSmooth O P₀ H₀ β
          (complexFibreMLChartForm C σ hSmooth i ξ hξ hξc hξs) j z =
        (complexFibrePartitionChartWeight C σ hSmooth O P₀ j z : ℂ) * E j.val z := by
    intro j z
    simp only [E, ht]
    rfl
  have hzero : ∀ j z, z ∉ (φ j).target → E j z = 0 := by
    intro j z hz
    simp only [E, complexFibreMLChartForm_coefficient, if_neg hz, mul_zero]
  have hrecv : ∀ j z, z ∈ (φ j).target → (φ j).symm z ∉ (φ i).source → E j z = 0 := by
    intro j z hz hj
    simp only [E, complexFibreMLChartForm_coefficient, if_pos hz,
      complexFibreMLFormCoeff_of_not_source C σ hSmooth i ξ j z hj, mul_zero]
  have htransport : ∀ j z, z ∈ ((φ j).symm.trans (φ i)).source →
      E j z = (Complex.normSq (deriv ((φ j).symm.trans (φ i)) z) : ℂ) *
        E i (((φ j).symm.trans (φ i)) z) := by
    intro j z hz
    have ht' := t.property.2.1 j i z hz
    have hα := complexFibreOriginalFormCoefficient_transition C σ hSmooth O
      (complexFibreMLChartForm C σ hSmooth i ξ hξ hξc hξs) j i hz
    have hg := complexFibreLineFrameCoefficient_ne_zero C σ hSmooth O j i z hz
    simp only [E]
    rw [ht', hα, Complex.normSq_eq_conj_mul_self]
    simp only [Complex.star_def]
    field_simp
  have hint : ∀ j : (P₀).frames, Integrable (fun z : ℂ =>
      (complexFibrePartitionChartWeight C σ hSmooth O P₀ j z : ℂ) * E j.val z) := by
    intro j
    have := complexFibreSupportedFormPairingDensity_integrable C σ hSmooth O P₀ H₀ β
      (complexFibreMLChartForm C σ hSmooth i ξ hξ hξc hξs) j
    have heq : (fun z : ℂ =>
        (complexFibrePartitionChartWeight C σ hSmooth O P₀ j z : ℂ) * E j.val z) =
        complexFibreSupportedFormPairingDensity C σ hSmooth O P₀ H₀ β
          (complexFibreMLChartForm C σ hSmooth i ξ hξ hξc hξs) j :=
      funext fun z => (hd j z).symm
    rw [heq]
    exact this
  rw [complexFibreIntegratedFormPairing]
  simp only [hd]
  rw [complexFibreSupportedDensity_partition_integral C σ hSmooth O P₀ i E hzero hrecv
    htransport hint]
  congr 1
  funext z
  simp only [E, complexFibreMLChartForm_coefficient_self]

/-- **Dolbeault solvability for a chart-supported smooth (0,1)-form.** If the chart
coefficient `ξ` integrates to zero against every complementary holomorphic section, the
form is `∂̄` of an actual global smooth section. -/
theorem complexFibreMLChartForm_exists_dbar_primitive
    (hperp : ∀ t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth O,
      ∫ z, t.val i z * ξ z = 0) :
    ∃ s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤,
      complexFibreOpenLineDbar C σ hSmooth O ⊤ s =
        complexFibreMLChartForm C σ hSmooth i ξ hξ hξc hξs := by
  have hclosed : IsClosed ((LinearMap.range (ContinuousLinearMap.toLinearMap
      (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P₀ A₀ H₀)) :
        Submodule ℂ (ComplexFibreFormL2 C σ hSmooth O P₀ H₀)) :
          Set (ComplexFibreFormL2 C σ hSmooth O P₀ H₀)) :=
    complexFibreIntegratedGlobalGraphDerivative_isClosed_range C σ hSmooth O P₀ A₀ H₀
  haveI := hclosed.completeSpace_coe
  have hmem : complexFibreSmoothFormToL2 C σ hSmooth O P₀ H₀
      (complexFibreMLChartForm C σ hSmooth i ξ hξ hξc hξs) ∈
        LinearMap.range (ContinuousLinearMap.toLinearMap
          (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P₀ A₀ H₀)) := by
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range (ContinuousLinearMap.toLinearMap
      (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P₀ A₀ H₀))),
      Submodule.mem_orthogonal]
    intro c hc
    obtain ⟨g, hgc⟩ : ∃ g : ComplexFibreIntegratedHarmonicOne C σ hSmooth O P₀ A₀ H₀,
        complexFibreSmoothFormToL2 C σ hSmooth O P₀ H₀
          (complexFibreIntegratedHarmonicOne_smoothRepresentative
            C σ hSmooth O P₀ A₀ H₀ g) = c :=
      ⟨(complexFibreIntegratedHarmonicOneEquivOrthogonal C σ hSmooth O P₀ A₀ H₀).symm ⟨c, hc⟩,
        (complexFibreIntegratedHarmonicOne_smoothRepresentative_toL2 C σ hSmooth O P₀ A₀ H₀ _).trans
          (complexFibreIntegratedHarmonicOneEquivOrthogonal_symm_input
            C σ hSmooth O P₀ A₀ H₀ ⟨c, hc⟩)⟩
    rw [← hgc, complexFibreSmoothFormToL2_inner,
      complexFibreMLChartForm_pairing C σ hSmooth i ξ hξ hξc hξs _
        (complexFibreIntegratedHarmonicOneToComplementaryHolomorphic C σ hSmooth O P₀ A₀ H₀ g)
        (complexFibreIntegratedHarmonicOneToComplementaryHolomorphic_apply
          C σ hSmooth O P₀ A₀ H₀ g)]
    exact hperp _
  obtain ⟨g, hg⟩ := hmem
  exact complexFibreIntegratedGlobalGraph_smooth_primitive C σ hSmooth O P₀ A₀ H₀ g _ hg

end Solve

end ArithCoh.Archimedean
