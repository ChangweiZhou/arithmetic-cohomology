module

public import RequestProject.Jorgenson.JoLu.ScalarConjLocal
public import RequestProject.Jorgenson.Surface.AtlasPort.SupportedDensityPartition
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedLineEnergy
public import RequestProject.Jorgenson.Surface.AtlasScalarPolyakov

/-!
# Complex conjugation of smooth sections of the trivial line, and `‖∂̄ū‖ = ‖∂̄u‖`

On a scalar atlas (`IsScalarAtlas`: trivial cocycle) the complex conjugate of a smooth section is a
smooth section (`conjSec`). Its coefficients are the conjugates (`coeff_conjSec`), its `∂̄`
coefficient is the conjugate of `∂ u` (`dbarCoeff_conjSec`), so its scalar energy is that of `u`
and, with the unit metric, **its `∂̄` energy is that of `u`** (`dbarEnergy_conjSec`):
`Σᵢ ∫ ρᵢ |∂uᵢ|² = Σᵢ ∫ ρᵢ |∂̄uᵢ|²` (Stokes on the closed surface).

Proof: write `u = Σₖ ρₖ u`; the `(k)` term of the sesquilinear density
`∂a · conj ∂u − ∂̄a · conj ∂̄u` (with `a = ρₖ u`) is supported in chart `k` and transforms with
`|T'|²`, so its partition integral collapses to chart `k`
(`complexFibreSupportedDensity_partition_integral`), where it is `∫ (∂a ∂̄ū − ∂̄a ∂ū) = 0`
(`integral_wedge_eq_zero`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarConj

open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Archimedean (localDbar localDbar_eq_of_eventuallyEq localDbar_comp_of_hasDerivAt)

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (h𝔛 : IsScalarAtlas 𝔛)

/-- The chosen chart representative of a smooth section. -/
abbrev rep (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) : ℂ → ℂ :=
  complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i

theorem openTarget_eq (i : 𝔛.ι) :
    (complexFibreOpenLineFrameChart 𝔛 ⊤ i).target = (complexFibreLineFrameChart 𝔛 i).target := by
  rw [complexFibreOpenLineFrameChart_target]; simp

theorem rep_contDiffOn (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) :
    ContDiffOn ℝ ∞ (rep f i) (complexFibreLineFrameChart 𝔛 i).target := by
  have h := (complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f i).1
  rwa [openTarget_eq] at h

theorem rep_differentiableAt (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) : DifferentiableAt ℝ (rep f i) z :=
  ((rep_contDiffOn f i).contDiffAt
    ((complexFibreLineFrameChart 𝔛 i).open_target.mem_nhds hz)).differentiableAt (by simp)

/-! ### The conjugate section -/

include h𝔛 in
/-- **The complex conjugate of a smooth section of the trivial line.** -/
def conjSec (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ :=
  ⟨fun i z => star (f.val i z), fun i => ⟨star ∘ rep f i,
      Complex.conjCLE.contDiff.comp_contDiffOn
        (complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f i).1,
      fun z => by
        change star (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i z.val) = star (f.val i z)
        rw [(complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f i).2 z]⟩,
    fun i j z hz => by
      change star (f.val i ⟨z, hz.1⟩) = complexFibreLineFrameCoefficient 𝔛 i j z *
        star (f.val j ⟨_, _⟩)
      rw [f.property.2 i j z hz, h𝔛.coeff_open i j hz, one_mul, one_mul]⟩

theorem conjSec_val (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) (z) :
    (conjSec h𝔛 f).val i z = star (f.val i z) := rfl

theorem conjSec_add (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    conjSec h𝔛 (f + g) = conjSec h𝔛 f + conjSec h𝔛 g := by
  apply Subtype.ext; funext i z
  change star (f.val i z + g.val i z) = star (f.val i z) + star (g.val i z)
  exact star_add _ _

theorem conjSec_smul_real (r : ℝ) (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    conjSec h𝔛 ((r : ℂ) • f) = (r : ℂ) • conjSec h𝔛 f := by
  apply Subtype.ext; funext i z
  change star ((r : ℂ) * f.val i z) = (r : ℂ) * star (f.val i z)
  rw [star_mul', show star (r : ℂ) = (r : ℂ) from Complex.conj_ofReal r]

theorem conjSec_conjSec (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    conjSec h𝔛 (conjSec h𝔛 f) = f := by
  apply Subtype.ext; funext i z
  exact star_star _

theorem coeff_conjSec (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) (z : ℂ) :
    complexFibreOriginalLineCoefficient 𝔛 (conjSec h𝔛 f) i z =
      star (complexFibreOriginalLineCoefficient 𝔛 f i z) := by
  classical
  unfold complexFibreOriginalLineCoefficient
  split_ifs
  · rfl
  · exact (star_zero _).symm

theorem dbarCoeff_eq (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreOriginalLineDbarCoefficient 𝔛 f i z = localDbar (rep f i) z :=
  complexFibreOriginalLineDbarCoefficient_eq_representative 𝔛 f i hz

theorem dbarCoeff_off (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) {z : ℂ}
    (hz : z ∉ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreOriginalLineDbarCoefficient 𝔛 f i z = 0 := by
  classical
  rw [complexFibreOriginalLineDbarCoefficient, dif_neg hz]

theorem dbarCoeff_conjSec (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreOriginalLineDbarCoefficient 𝔛 (conjSec h𝔛 f) i z = star (wDel (rep f i) z) := by
  classical
  rw [complexFibreOriginalLineDbarCoefficient, dif_pos hz,
    complexFibreOpenLineDbar_apply_of_representative 𝔛 ⊤ (conjSec h𝔛 f) i (star ∘ rep f i) z
      (fun w => by
        change star (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i w.val) = star (f.val i w)
        rw [(complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f i).2 w]) ⟨hz, mem_univ _⟩]
  change localDbar (star ∘ rep f i) z * star (1 : ℂ) = _
  rw [star_one, mul_one, localDbar_star_comp]

/-! ### The scalar energy -/

theorem scalarEnergy_conjSec (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreIntegratedScalarEnergy 𝔛 P A H (conjSec h𝔛 f) =
      complexFibreIntegratedScalarEnergy 𝔛 P A H f := by
  unfold complexFibreIntegratedScalarEnergy complexFibreSupportedScalarEnergyDensity
    complexFibreLineScalarEnergyDensity
  simp only [coeff_conjSec]
  congr 1; funext i; congr 1; funext z
  rw [show ∀ x : ℂ, star x = (starRingEnd ℂ) x from fun _ => rfl, Complex.normSq_conj]

/-! ### Analytic helpers -/

theorem continuousOn_fderiv_apply {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℂ}
    (hG : ContDiffOn ℝ ∞ G U) (v : ℂ) : ContinuousOn (fun z => fderiv ℝ G z v) U :=
  (hG.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const

theorem continuousOn_wDel {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℂ} (hG : ContDiffOn ℝ ∞ G U) :
    ContinuousOn (wDel G) U := by
  have h : wDel G = fun z => (2 : ℂ)⁻¹ * (fderiv ℝ G z 1 - I * fderiv ℝ G z I) :=
    funext (wDel_eq G)
  rw [h]
  exact continuousOn_const.mul ((continuousOn_fderiv_apply hU hG 1).sub
    (continuousOn_const.mul (continuousOn_fderiv_apply hU hG I)))

theorem continuousOn_localDbar {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℂ}
    (hG : ContDiffOn ℝ ∞ G U) : ContinuousOn (localDbar G) U := by
  have h : localDbar G = fun z => (2 : ℂ)⁻¹ * (fderiv ℝ G z 1 + I * fderiv ℝ G z I) :=
    funext (localDbar_eq' G)
  rw [h]
  exact continuousOn_const.mul ((continuousOn_fderiv_apply hU hG 1).add
    (continuousOn_const.mul (continuousOn_fderiv_apply hU hG I)))

theorem continuous_mul_of_tsupport {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ q : ℂ → ℂ}
    (hψ : Continuous ψ) (hs : tsupport ψ ⊆ Ω) (hq : ContinuousOn q Ω) :
    Continuous (fun z => ψ z * q z) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ tsupport ψ
  · exact hψ.continuousAt.mul (hq.continuousAt (hΩ.mem_nhds (hs hz)))
  · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    exact (notMem_tsupport_iff_eventuallyEq.mp hz).mono (fun y hy => by
      change ψ y = 0 at hy
      simp only [hy, zero_mul])

theorem wDel_of_eventuallyEq_zero {G : ℂ → ℂ} {z : ℂ} (h : G =ᶠ[𝓝 z] fun _ => 0) :
    wDel G z = 0 := by
  rw [wDel_eq_of_eventuallyEq h, wDel_eq]; simp

theorem localDbar_of_eventuallyEq_zero {G : ℂ → ℂ} {z : ℂ} (h : G =ᶠ[𝓝 z] fun _ => 0) :
    localDbar G z = 0 := by
  rw [localDbar_eq_of_eventuallyEq h, localDbar_eq']; simp

/-! ### The Stokes identity -/

section Stokes

variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)

/-- The `k`-th piece `ρₖ u` in chart `i`. -/
def pieceRep (k : P.frames) (i : 𝔛.ι) (z : ℂ) : ℂ :=
  (P.weight k ((complexFibreLineFrameChart 𝔛 i).symm z) : ℂ) * rep f i z

/-- The `k`-th sesquilinear density `∂(ρₖu) · conj ∂u − ∂̄(ρₖu) · conj ∂̄u` in chart `i`. -/
def pieceDensity (k : P.frames) (i : 𝔛.ι) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ (complexFibreLineFrameChart 𝔛 i).target then
    wDel (pieceRep P f k i) z * star (wDel (rep f i) z) -
      localDbar (pieceRep P f k i) z * star (localDbar (rep f i) z) else 0

theorem weight_chart_contDiffOn (k : P.frames) (i : 𝔛.ι) :
    ContDiffOn ℝ ∞ (fun z => (P.weight k ((complexFibreLineFrameChart 𝔛 i).symm z) : ℂ))
      (complexFibreLineFrameChart 𝔛 i).target :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (P.smooth k i)

theorem pieceRep_contDiffOn (k : P.frames) (i : 𝔛.ι) :
    ContDiffOn ℝ ∞ (pieceRep P f k i) (complexFibreLineFrameChart 𝔛 i).target :=
  (weight_chart_contDiffOn P k i).mul (rep_contDiffOn f i)

theorem pieceRep_differentiableAt (k : P.frames) (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    DifferentiableAt ℝ (pieceRep P f k i) z :=
  ((pieceRep_contDiffOn P f k i).contDiffAt
    ((complexFibreLineFrameChart 𝔛 i).open_target.mem_nhds hz)).differentiableAt (by simp)

theorem sum_pieceRep_eventuallyEq (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    (fun w => ∑ k ∈ (Finset.univ : Finset P.frames), pieceRep P f k i w) =ᶠ[𝓝 z] rep f i := by
  filter_upwards [(complexFibreLineFrameChart 𝔛 i).open_target.mem_nhds hz] with w _
  simp only [pieceRep, ← Finset.sum_mul]
  rw [← Complex.ofReal_sum, P.sum_one, Complex.ofReal_one, one_mul]

open Classical in
theorem sum_pieceDensity (i : 𝔛.ι) (z : ℂ) :
    ∑ k : P.frames, pieceDensity P f k i z =
      if z ∈ (complexFibreLineFrameChart 𝔛 i).target then
        ((Complex.normSq (wDel (rep f i) z) : ℝ) : ℂ) -
          ((Complex.normSq (localDbar (rep f i) z) : ℝ) : ℂ) else 0 := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target
  · simp only [pieceDensity, if_pos hz]
    have hd : ∀ k ∈ (Finset.univ : Finset P.frames), DifferentiableAt ℝ (pieceRep P f k i) z :=
      fun k _ => pieceRep_differentiableAt P f k i hz
    have h1 := (wDel_sum Finset.univ hd).symm
    have h2 := (localDbar_sum Finset.univ hd).symm
    rw [wDel_eq_of_eventuallyEq (sum_pieceRep_eventuallyEq P f i hz)] at h1
    rw [localDbar_eq_of_eventuallyEq (sum_pieceRep_eventuallyEq P f i hz)] at h2
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← h1, ← h2]
    simp only [show ∀ x : ℂ, star x = (starRingEnd ℂ) x from fun _ => rfl, Complex.mul_conj]
  · simp only [pieceDensity, if_neg hz, Finset.sum_const_zero]

theorem pieceDensity_continuousOn (k : P.frames) (i : 𝔛.ι) :
    ContinuousOn (pieceDensity P f k i) (complexFibreLineFrameChart 𝔛 i).target := by
  classical
  have hU := (complexFibreLineFrameChart 𝔛 i).open_target
  have hc : ContinuousOn (fun z => wDel (pieceRep P f k i) z * star (wDel (rep f i) z) -
      localDbar (pieceRep P f k i) z * star (localDbar (rep f i) z))
      (complexFibreLineFrameChart 𝔛 i).target :=
    ((continuousOn_wDel hU (pieceRep_contDiffOn P f k i)).mul
        (continuous_star.comp_continuousOn (continuousOn_wDel hU (rep_contDiffOn f i)))).sub
      ((continuousOn_localDbar hU (pieceRep_contDiffOn P f k i)).mul
        (continuous_star.comp_continuousOn (continuousOn_localDbar hU (rep_contDiffOn f i))))
  refine hc.congr fun z hz => ?_
  simp only [pieceDensity, if_pos hz]

theorem chartWeight_complex_continuous (i : P.frames) :
    Continuous (fun z => (complexFibrePartitionChartWeight 𝔛 P i z : ℂ)) :=
  Complex.continuous_ofReal.comp (complexFibrePartitionChartWeight_contDiff 𝔛 P i).continuous

theorem chartWeight_complex_tsupport (i : P.frames) :
    tsupport (fun z => (complexFibrePartitionChartWeight 𝔛 P i z : ℂ)) ⊆
      (complexFibreLineFrameChart 𝔛 i.val).target :=
  (tsupport_comp_subset Complex.ofReal_zero _).trans
    ((complexFibrePartitionChartWeight_tsupport 𝔛 P i).trans
      (complexFibrePartitionChartCompact_subset 𝔛 P i))

theorem chartWeight_complex_hasCompactSupport (i : P.frames) :
    HasCompactSupport (fun z => (complexFibrePartitionChartWeight 𝔛 P i z : ℂ)) :=
  (complexFibrePartitionChartWeight_hasCompactSupport 𝔛 P i).comp_left Complex.ofReal_zero

theorem integrable_chartWeight_mul {i : P.frames} {q : ℂ → ℂ}
    (hq : ContinuousOn q (complexFibreLineFrameChart 𝔛 i.val).target) :
    Integrable (fun z => (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) * q z) :=
  (continuous_mul_of_tsupport (complexFibreLineFrameChart 𝔛 i.val).open_target
      (chartWeight_complex_continuous P i) (chartWeight_complex_tsupport P i)
      hq).integrable_of_hasCompactSupport
    (chartWeight_complex_hasCompactSupport P i).mul_right

include h𝔛 in
theorem rep_eventuallyEq_comp (i k : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 k)).source) :
    rep f i =ᶠ[𝓝 z] rep f k ∘ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 k)) := by
  set T := (complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 k)
  filter_upwards [T.open_source.mem_nhds hz] with w hw
  have hwi : w ∈ (complexFibreLineFrameChart 𝔛 i).target := hw.1
  have hwk : T w ∈ (complexFibreLineFrameChart 𝔛 k).target :=
    (complexFibreLineFrameChart 𝔛 k).map_source hw.2
  show complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i w =
    complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f k (T w)
  rw [← complexFibreOriginalLineCoefficient_eq_representative 𝔛 f i hwi,
    ← complexFibreOriginalLineCoefficient_eq_representative 𝔛 f k hwk,
    complexFibreOriginalLineCoefficient_transition 𝔛 f i k hw]
  change 𝔛.coeff i k w * _ = _
  rw [h𝔛 i k w hw, one_mul]

include h𝔛 in
theorem pieceRep_eventuallyEq_comp (k : P.frames) (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 k.val)).source) :
    pieceRep P f k i =ᶠ[𝓝 z] pieceRep P f k k.val ∘ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 k.val)) := by
  set T := (complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 k.val)
  filter_upwards [T.open_source.mem_nhds hz, rep_eventuallyEq_comp h𝔛 f i k.val hz] with w hw hr
  simp only [pieceRep, Function.comp_apply]
  rw [hr]
  congr 3
  exact ((complexFibreLineFrameChart 𝔛 k.val).left_inv hw.2).symm

include h𝔛 in
theorem pieceDensity_transport (k : P.frames) (i : 𝔛.ι) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 k.val)).source) :
    pieceDensity P f k i z = (Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 k.val)) z) : ℂ) *
      pieceDensity P f k k.val (((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 k.val)) z) := by
  classical
  set T := (complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 k.val)
  have hzi : z ∈ (complexFibreLineFrameChart 𝔛 i).target := hz.1
  have hzk : T z ∈ (complexFibreLineFrameChart 𝔛 k.val).target :=
    (complexFibreLineFrameChart 𝔛 k.val).map_source hz.2
  have hT : HasDerivAt T (deriv T z) z :=
    ((complexFibreLineFrameChart_transition_analyticOnNhd 𝔛 i k.val) z hz).differentiableAt.hasDerivAt
  have hA := pieceRep_eventuallyEq_comp h𝔛 P f k i hz
  have hR := rep_eventuallyEq_comp h𝔛 f i k.val hz
  have dA := pieceRep_differentiableAt P f k k.val hzk
  have dR := rep_differentiableAt f k.val hzk
  simp only [pieceDensity, if_pos hzi, if_pos hzk]
  rw [wDel_eq_of_eventuallyEq hA, wDel_eq_of_eventuallyEq hR, localDbar_eq_of_eventuallyEq hA,
    localDbar_eq_of_eventuallyEq hR, wDel_comp dA hT, wDel_comp dR hT,
    localDbar_comp_of_hasDerivAt dA hT, localDbar_comp_of_hasDerivAt dR hT]
  have hn : ((Complex.normSq (deriv T z) : ℝ) : ℂ) = deriv T z * star (deriv T z) :=
    (Complex.mul_conj _).symm
  rw [hn]
  simp only [star_mul', star_star]
  ring

theorem pieceDensity_receiving (k : P.frames) (i : 𝔛.ι) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target)
    (hzk : (complexFibreLineFrameChart 𝔛 i).symm z ∉ (complexFibreLineFrameChart 𝔛 k.val).source) :
    pieceDensity P f k i z = 0 := by
  classical
  have hopen : IsOpen ((complexFibreLineFrameChart 𝔛 i).target ∩
      (complexFibreLineFrameChart 𝔛 i).symm ⁻¹' (tsupport (P.weight k))ᶜ) :=
    (complexFibreLineFrameChart 𝔛 i).continuousOn_symm.isOpen_inter_preimage
      (complexFibreLineFrameChart 𝔛 i).open_target (isClosed_tsupport _).isOpen_compl
  have hmem : z ∈ (complexFibreLineFrameChart 𝔛 i).target ∩
      (complexFibreLineFrameChart 𝔛 i).symm ⁻¹' (tsupport (P.weight k))ᶜ :=
    ⟨hz, fun h => hzk (P.support k h)⟩
  have h0 : pieceRep P f k i =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hmem] with w hw
    simp only [pieceRep, image_eq_zero_of_notMem_tsupport hw.2, Complex.ofReal_zero, zero_mul]
  simp only [pieceDensity, if_pos hz, wDel_of_eventuallyEq_zero h0,
    localDbar_of_eventuallyEq_zero h0, zero_mul, sub_zero]

include h𝔛 in
/-- **Collapse**: the partition integral of the `k`-th density is its chart-`k` integral. -/
theorem sum_integral_pieceDensity (k : P.frames) :
    (∑ i : P.frames, ∫ z : ℂ,
      (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) * pieceDensity P f k i.val z) =
        ∫ z : ℂ, pieceDensity P f k k.val z :=
  complexFibreSupportedDensity_partition_integral 𝔛 P k.val (pieceDensity P f k)
    (fun i z hz => by classical simp only [pieceDensity, if_neg hz])
    (fun i z hz hzk => pieceDensity_receiving P f k i z hz hzk)
    (fun i z hz => pieceDensity_transport h𝔛 P f k i z hz)
    (fun i => integrable_chartWeight_mul P (pieceDensity_continuousOn P f k i.val))

/-- **Chart Stokes**: the chart-`k` integral of the `k`-th density vanishes. -/
theorem integral_pieceDensity_self (k : P.frames) :
    (∫ z : ℂ, pieceDensity P f k k.val z) = 0 := by
  classical
  set U := (complexFibreLineFrameChart 𝔛 k.val).target
  have hU : IsOpen U := (complexFibreLineFrameChart 𝔛 k.val).open_target
  set a : ℂ → ℂ := fun z => (complexFibrePartitionChartWeight 𝔛 P k z : ℂ) * rep f k.val z
  set c : ℂ → ℂ := star ∘ rep f k.val
  have hcU : ContDiffOn ℝ ∞ c U := Complex.conjCLE.contDiff.comp_contDiffOn (rep_contDiffOn f k.val)
  have hsa : tsupport a ⊆ U := tsupport_mul_subset_left.trans (chartWeight_complex_tsupport P k)
  have hwc : ContDiff ℝ ∞ (fun z => (complexFibrePartitionChartWeight 𝔛 P k z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (complexFibrePartitionChartWeight_contDiff 𝔛 P k)
  have ha : ContDiff ℝ ∞ a :=
    contDiff_of_contDiffOn_tsupport hU (hwc.contDiffOn.mul (rep_contDiffOn f k.val)) hsa
  have hac : HasCompactSupport a := (chartWeight_complex_hasCompactSupport P k).mul_right
  have hpt : ∀ z, pieceDensity P f k k.val z =
      wDel a z * localDbar c z - localDbar a z * wDel c z := by
    intro z
    by_cases hz : z ∈ U
    · have he : pieceRep P f k k.val =ᶠ[𝓝 z] a := by
        filter_upwards [hU.mem_nhds hz] with w hw
        simp only [pieceRep, a, complexFibrePartitionChartWeight_apply 𝔛 P k hw]
      have hz2 : z ∈ (complexFibreLineFrameChart 𝔛 k.val).target := hz
      simp only [pieceDensity, if_pos hz2]
      rw [wDel_eq_of_eventuallyEq he, localDbar_eq_of_eventuallyEq he, localDbar_star_comp,
        wDel_star_comp]
    · have hz' : z ∉ tsupport a := fun h => hz (hsa h)
      have h0 : a =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hz'
      have hz2 : z ∉ (complexFibreLineFrameChart 𝔛 k.val).target := hz
      simp only [pieceDensity, if_neg hz2, wDel_of_eventuallyEq_zero h0,
        localDbar_of_eventuallyEq_zero h0, zero_mul, sub_zero]
  simp_rw [hpt]
  exact integral_wedge_eq_zero hU ha hac hsa hcU

end Stokes

include h𝔛 in
/-- **`‖∂̄ū‖² = ‖∂̄u‖²`** for a smooth section `u` of the trivial line with the unit metric. -/
theorem dbarEnergy_conjSec (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (hH : ∀ i z, H.weight i z = 1)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreIntegratedDbarEnergy 𝔛 P H (conjSec h𝔛 f) =
      complexFibreIntegratedDbarEnergy 𝔛 P H f := by
  classical
  have hint : ∀ (g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : P.frames),
      Integrable (complexFibreSupportedDbarEnergyDensity 𝔛 P H g i) :=
    fun g i => complexFibreSupportedDbarEnergyDensity_integrable 𝔛 P H g i
  -- the pointwise identity
  have hpt : ∀ (i : P.frames) (z : ℂ),
      ((complexFibreSupportedDbarEnergyDensity 𝔛 P H (conjSec h𝔛 f) i z -
        complexFibreSupportedDbarEnergyDensity 𝔛 P H f i z : ℝ) : ℂ) =
      ∑ k : P.frames, (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) *
        pieceDensity P f k i.val z := by
    intro i z
    rw [← Finset.mul_sum, sum_pieceDensity]
    by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
    · rw [if_pos hz]
      simp only [complexFibreSupportedDbarEnergyDensity, complexFibreLineDbarEnergyDensity, hH,
        one_mul, dbarCoeff_conjSec h𝔛 f i.val hz, dbarCoeff_eq f i.val hz]
      rw [show ∀ x : ℂ, star x = (starRingEnd ℂ) x from fun _ => rfl, Complex.normSq_conj]
      push_cast; ring
    · rw [if_neg hz]
      simp [complexFibreSupportedDbarEnergyDensity, complexFibrePartitionChartWeight, hz]
  have hdiff : ((complexFibreIntegratedDbarEnergy 𝔛 P H (conjSec h𝔛 f) -
      complexFibreIntegratedDbarEnergy 𝔛 P H f : ℝ) : ℂ) = 0 := by
    unfold complexFibreIntegratedDbarEnergy
    rw [← Finset.sum_sub_distrib]
    simp_rw [← integral_sub (hint _ _) (hint _ _)]
    push_cast
    simp_rw [← integral_complex_ofReal, hpt]
    rw [Finset.sum_congr rfl fun i _ => integral_finset_sum _ fun k _ =>
      integrable_chartWeight_mul P (pieceDensity_continuousOn P f k i.val)]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [sum_integral_pieceDensity h𝔛 P f k, integral_pieceDensity_self P f k]
  have := Complex.ofReal_eq_zero.mp hdiff
  linarith

end ArithCoh.Jorgenson.JoLu.ScalarConj
