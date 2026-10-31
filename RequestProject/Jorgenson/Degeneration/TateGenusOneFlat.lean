module

public import RequestProject.Jorgenson.Degeneration.TateSpinIdentification
public import RequestProject.Jorgenson.Surface.AtlasIndependenceBiholomorphic
public import RequestProject.Jorgenson.Surface.AtlasIndependencePlumbing
public import RequestProject.Jorgenson.Surface.PaperJTorusSpectrum
public import RequestProject.Jorgenson.Surface.SpinPolyakov

/-!
# Genus-one vanishing on the Tate fibre, flat metric

On `Fiber tateBase τ` with Codex's differential atlas `D` and Codex's spin atlas
`tateFiberSpin τ`, take the **flat metric** `tateFlatD τ` (the flat torus metric `|dw|²` pulled
back along the Tate biholomorphism Φ and read in Codex's charts). Then

* `tateFlat_spinSpectrumMatch`, `tateFlat_scalarSpectrumMatch`: the positive spectra of `4 • ∂̄*∂̄`
  of the AtlasPort S-data and O-data are the explicit flat-torus spectra
  `torusEigenvalue (tateA τ) (tateB τ) true (tateDelta τ)` and `… false false`;
* `tateFlat_spin_zeroModes`: `h⁰(S) = 0` at the flat metric;
* `tateFlat_surfacePaperJ_eq_zero`: J of `(Fiber tateBase τ, flat, Codex's spin line)` with
  `Ω = (τ′)` and the characteristic of `tateSpinKind τ` vanishes.

**Route.** The S-data on `D` and the flat spin data on the pulled-back torus charts are two
sub-atlases of `tateCommonLine τ` (`CommonAtlasData`, densities restricted from one flat metric
`tateFlatComb τ` on the combined charts), hence have the same resolvent multiplicities. The
torus-chart data, pushed to `FlatTorus` along `Φ⁻¹` (`pullbackAtlas`), are exactly in the shape of
`torus_positiveSpectrumMatch` (charts `torusChart`, cocycle `charExp`, unit densities). The
scalar side is the same with `scalarCommonAtlasData`. No `sorry`, no axioms.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff Manifold Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Archimedean.AtlasPort.AtlasIndependence
open ArithCoh.Archimedean.AtlasPort.PaperJ
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Archimedean.AtlasPort.PaperJ.TorusSpectrum
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.ForwardFlatTorus

/-! ### Generic facts -/

section Generic

variable {𝔐₁ : Type} [TopologicalSpace 𝔐₁] [CompactSpace 𝔐₁] [T2Space 𝔐₁] {𝔛₁ : LineAtlas 𝔐₁}
  {P₁ : ComplexFibreFiniteFramePartition 𝔛₁} {A₁ : ComplexFibreSmoothAreaDensity 𝔛₁}
  {H₁ : ComplexFibreSmoothLineCoefficientMetric 𝔛₁}
  {𝔐₂ : Type} [TopologicalSpace 𝔐₂] [CompactSpace 𝔐₂] [T2Space 𝔐₂] {𝔛₂ : LineAtlas 𝔐₂}
  {P₂ : ComplexFibreFiniteFramePartition 𝔛₂} {A₂ : ComplexFibreSmoothAreaDensity 𝔛₂}
  {H₂ : ComplexFibreSmoothLineCoefficientMetric 𝔛₂}

/-- A positive-spectrum identification transfers along equal resolvent multiplicities. -/
theorem positiveSpectrumMatch_of_finrankMatch {κ : Type*} {ν : κ → ℝ} {c : ℝ}
    (h : ResolventFinrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂)
    (hm : PositiveSpectrumMatch 𝔛₂ P₂ A₂ H₂ ν c) : PositiveSpectrumMatch 𝔛₁ P₁ A₁ H₁ ν c := by
  obtain ⟨e, he⟩ := hm
  exact ⟨(positiveIndexEquiv 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h).trans e,
    fun i => he (positiveIndexEquiv 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h i)⟩

end Generic

section GenericAtlas

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

theorem lineAtlas_transition_mem (i j : 𝔛.ι) :
    transition 𝔛.chart i j ∈ complexGroupoid := by
  have hs : ((𝔛.chart i).symm.trans (𝔛.chart j)).symm = (𝔛.chart j).symm.trans (𝔛.chart i) := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  refine P1.mem_complexGroupoid_of ((𝔛.transition_analytic i j).contDiffOn_of_completeSpace) ?_
  change ContDiffOn ℂ ∞ ⇑((𝔛.chart i).symm.trans (𝔛.chart j)).symm
    ((𝔛.chart i).symm.trans (𝔛.chart j)).symm.source
  rw [hs]
  exact (𝔛.transition_analytic j i).contDiffOn_of_completeSpace

/-- A finite partition of unity on any line atlas (it only depends on the charts). -/
def anyPartition : ComplexFibreFiniteFramePartition 𝔛 :=
  let Q := scalarFramePartition 𝔛.chart 𝔛.cover (lineAtlas_transition_mem 𝔛)
  ⟨Q.frames, Q.cover, Q.weight, Q.smooth, Q.nonneg, Q.sum_one, Q.support⟩

/-- The unit area density, when all transitions are isometric translations-like (`|T'| = 1`). -/
def oneArea (hd : ∀ i j z, z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source →
      Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) = 1) :
    ComplexFibreSmoothAreaDensity 𝔛 where
  weight _ _ := 1
  smooth _ := contDiffOn_const
  positive _ _ _ := one_pos
  transition i j z hz := by rw [hd i j z hz, one_mul]

/-- The unit line metric, when all cocycle values are unimodular. -/
def oneMetric (hc : ∀ i j z, z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source →
      Complex.normSq (complexFibreLineFrameCoefficient 𝔛 j i
        (((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)) z)) = 1) :
    ComplexFibreSmoothLineCoefficientMetric 𝔛 where
  weight _ _ := 1
  smooth _ := contDiffOn_const
  positive _ _ _ := one_pos
  transition i j z hz := by rw [hc i j z hz, one_mul]

end GenericAtlas

theorem normSq_charExp (ε δ : Bool) (q : ℝ × ℝ) : Complex.normSq (charExp ε δ q) = 1 := by
  rw [Complex.normSq_eq_norm_sq, charExp,
    show (π : ℂ) * Complex.I * ((bit ε * q.1 + bit δ * q.2 : ℝ) : ℂ) =
      ((π * (bit ε * q.1 + bit δ * q.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
  norm_num

/-! ### The flat metric -/

theorem tateChart_transition_deriv (τ : Parameter) (k l : Bool × Bool) {z : ℂ}
    (hz : z ∈ (transition (tateChart τ) k l).source) :
    deriv (transition (tateChart τ) k l) z = 1 := by
  rw [tateChart_transition_coe]
  exact torusTransition_deriv _ _ _ k l ((mem_tateChart_transition_source τ k l z).mp hz)

/-- The flat metric `|dw|²` in the pulled-back torus charts (weight 1). -/
def tateFlatMetric (τ : Parameter) : AtlasMetric (tateChart τ) where
  cover := (tatePulledAtlas τ).cover
  holomorphic := (tatePulledAtlas τ).holo
  weight _ _ := 1
  smooth _ := contDiffOn_const
  positive _ _ _ := one_pos
  transform i j z hz := by
    change (1 : ℝ) = Complex.normSq (deriv (transition (tateChart τ) i j) z) * 1
    rw [tateChart_transition_deriv τ i j hz, map_one, one_mul]

theorem tate_all_mem_maximal (τ : Parameter) :
    letI := fiberChartedSpace tateBase τ
    ∀ α : (Bool × Bool) ⊕ ((tateP1Atlas.ι ⊕ Unit) ⊕ (Bool × Bool)),
      Sum.elim (tateChart τ) (tateCombChart τ) α ∈ complexGroupoid.maximalAtlas (Fiber tateBase τ) := by
  letI := fiberChartedSpace tateBase τ
  rintro (k | a | k)
  · exact tateChart_mem_maximalAtlas τ k
  · exact tateD_mem_maximalAtlas τ a
  · exact tateChart_mem_maximalAtlas τ k

theorem tateFlatComb_holo (τ : Parameter)
    (α β : (Bool × Bool) ⊕ ((tateP1Atlas.ι ⊕ Unit) ⊕ (Bool × Bool))) :
    transition (Sum.elim (tateChart τ) (tateCombChart τ)) α β ∈ complexGroupoid := by
  letI := fiberChartedSpace tateBase τ
  exact complexGroupoid.compatible_of_mem_maximalAtlas (tate_all_mem_maximal τ α)
    (tate_all_mem_maximal τ β)

theorem tateFlatD_holo (τ : Parameter) (α β : (Bool × Bool) ⊕ (tateP1Atlas.ι ⊕ Unit)) :
    transition (Sum.elim (tateChart τ) (tateD τ)) α β ∈ complexGroupoid := by
  letI := fiberChartedSpace tateBase τ
  have hm : ∀ α : (Bool × Bool) ⊕ (tateP1Atlas.ι ⊕ Unit),
      Sum.elim (tateChart τ) (tateD τ) α ∈ complexGroupoid.maximalAtlas (Fiber tateBase τ) := by
    rintro (k | a)
    · exact tateChart_mem_maximalAtlas τ k
    · exact tateD_mem_maximalAtlas τ a
  exact complexGroupoid.compatible_of_mem_maximalAtlas (hm α) (hm β)

/-- The flat metric read on the combined charts (Codex's ⊕ torus). -/
def tateFlatComb (τ : Parameter) : AtlasMetric (tateCombChart τ) :=
  (tateFlatMetric τ).rechart (tateCombChart τ) (tateFlatComb_holo τ) (tateSpinCombinedAtlas τ).cover

/-- Codex's differential atlas of the Tate fibre. -/
abbrev tateDiffAtlas (τ : Parameter) : FiniteHolAtlas (Fiber tateBase τ) :=
  plumbingDifferentialAtlas tateBase τ tateP1Atlas tateP1_hcharts
    (tateP1_he₁ ▸ tateP1_hcharts tateE1) (tateP1_he₂ ▸ tateP1_hcharts tateE2)

/-- **The flat metric on Codex's charts.** -/
def tateFlatD (τ : Parameter) : AtlasMetric (tateDiffAtlas τ).chart :=
  (tateFlatMetric τ).rechart (tateD τ) (tateFlatD_holo τ) (tateDiffAtlas τ).cover

theorem tateFlatComb_inl (τ : Parameter) (a : tateP1Atlas.ι ⊕ Unit) (z : ℂ) :
    (tateFlatComb τ).weight (.inl a) z = (tateFlatD τ).weight a z := rfl

theorem tateFlatComb_inr (τ : Parameter) (k : Bool × Bool) {z : ℂ}
    (hz : z ∈ (tateChart τ k).target) : (tateFlatComb τ).weight (.inr k) z = 1 := by
  have h := AtlasMetric.readWeight_eq (tateFlatMetric τ) (tateCombChart τ) (tateFlatComb_holo τ)
    (.inr k) hz k ((tateChart τ k).map_target hz)
  have hd : deriv (transition (Sum.elim (tateChart τ) (tateCombChart τ)) (.inr (.inr k)) (.inl k)) z
      = 1 := transition_deriv_self (tateChart τ) k hz
  change AtlasMetric.readWeight _ _ _ z = 1
  rw [h, hd]
  change Complex.normSq 1 * 1 = 1
  simp

/-! ### The torus side -/

/-- The common spin line restricted to the torus charts. -/
abbrev tateTorusLine (τ : Parameter) : LineAtlas (Fiber tateBase τ) :=
  restrictAtlas (tateCommonLine τ) Sum.inr (tateCommonLine_cover_inr τ)

/-- The trivial line on the torus charts. -/
abbrev tateTorusScalar (τ : Parameter) : LineAtlas (Fiber tateBase τ) :=
  scalarLineAtlas (tateChart τ) (tateFlatMetric τ).cover (tateFlatMetric τ).holomorphic

theorem tateMap_symm (τ : Parameter) (p : FlatTorus) : tateMap τ ((tateHomeomorph τ).symm p) = p := by
  rw [← tateHomeomorph_apply]
  exact (tateHomeomorph τ).apply_symm_apply p

/-- `Φ⁻¹ ≫ (Φ ≫ torusChart k) = torusChart k`. -/
theorem pullback_tateChart (τ : Parameter) (k : Bool × Bool) :
    (tateHomeomorph τ).symm.transOpenPartialHomeomorph (tateChart τ k) =
      torusChart (tateA τ) (tateB τ) (tateB_pos τ) k := by
  apply OpenPartialHomeomorph.ext
  · intro p
    change tateChart τ k ((tateHomeomorph τ).symm p) = _
    rw [tateChart_apply, tateMap_symm]
  · intro z
    rw [pullback_symm_apply]
    change tateHomeomorph τ ((tateHomeomorph τ).symm _) = _
    exact (tateHomeomorph τ).apply_symm_apply _
  · ext p
    rw [pullback_source, mem_preimage, mem_tateChart_source, tateMap_symm]

theorem tateCommonLine_restrict_inr_coeff_of_mem (τ : Parameter) (k l : Bool × Bool) {z : ℂ}
    (hz : z ∈ (transition (tateChart τ) k l).source) :
    (tateTorusLine τ).coeff k l z =
      charExp true (tateDelta τ)
        (lift k ((torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).symm z) -
          lift l ((torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).symm z)) := by
  rw [tateCommonLine_restrict_inr_coeff]
  change spinLineCoeff (torusSpin (tateA τ) (tateB τ) (tateB_pos τ) true (tateDelta τ)) k l z = _
  have hz' : z ∈ (transition (torusAtlas (tateA τ) (tateB τ) (tateB_pos τ)).chart k l).source :=
    (mem_tateChart_transition_source τ k l z).mp hz
  rw [spinLineCoeff_of_mem (torusSpin (tateA τ) (tateB τ) (tateB_pos τ) true (tateDelta τ)) k l hz']
  rfl

theorem tateTorusLine_deriv (τ : Parameter) (i j : Bool × Bool) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart (tateTorusLine τ) i).symm.trans
      (complexFibreLineFrameChart (tateTorusLine τ) j)).source) :
    Complex.normSq (deriv ((complexFibreLineFrameChart (tateTorusLine τ) i).symm.trans
      (complexFibreLineFrameChart (tateTorusLine τ) j)) z) = 1 := by
  change Complex.normSq (deriv (transition (tateChart τ) i j) z) = 1
  rw [tateChart_transition_deriv τ i j hz, map_one]

theorem tateTorusLine_coeff (τ : Parameter) (i j : Bool × Bool) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart (tateTorusLine τ) i).symm.trans
      (complexFibreLineFrameChart (tateTorusLine τ) j)).source) :
    Complex.normSq (complexFibreLineFrameCoefficient (tateTorusLine τ) j i
      (((complexFibreLineFrameChart (tateTorusLine τ) i).symm.trans
        (complexFibreLineFrameChart (tateTorusLine τ) j)) z)) = 1 := by
  change z ∈ (transition (tateChart τ) i j).source at hz
  have h2 : (tateChart τ i).symm z ∈ (tateChart τ j).source := hz.2
  have hw : transition (tateChart τ) i j z ∈ (transition (tateChart τ) j i).source := by
    refine ⟨(tateChart τ j).map_source h2, ?_⟩
    change (tateChart τ j).symm ((tateChart τ j) ((tateChart τ i).symm z)) ∈ (tateChart τ i).source
    rw [(tateChart τ j).left_inv h2]
    exact (tateChart τ i).map_target hz.1
  change Complex.normSq ((tateTorusLine τ).coeff j i (transition (tateChart τ) i j z)) = 1
  rw [tateCommonLine_restrict_inr_coeff_of_mem τ j i hw, normSq_charExp]

/-- Unit area density on the torus charts. -/
def tateTorusArea (τ : Parameter) : ComplexFibreSmoothAreaDensity (tateTorusLine τ) :=
  oneArea (tateTorusLine τ) (tateTorusLine_deriv τ)

/-- Unit (= flat spin) metric on the torus charts. -/
def tateTorusMetric (τ : Parameter) : ComplexFibreSmoothLineCoefficientMetric (tateTorusLine τ) :=
  oneMetric (tateTorusLine τ) (tateTorusLine_coeff τ)

/-- The torus-chart spin data pushed to `FlatTorus` along `Φ⁻¹`. -/
abbrev tateTorusPull (τ : Parameter) : LineAtlas FlatTorus :=
  pullbackAtlas (tateHomeomorph τ).symm (tateTorusLine τ)

abbrev tateTorusScalarPull (τ : Parameter) : LineAtlas FlatTorus :=
  pullbackAtlas (tateHomeomorph τ).symm (tateTorusScalar τ)

theorem tateTorusPull_chart (τ : Parameter) (k : Bool × Bool) :
    (tateTorusPull τ).chart k = torusChart (tateA τ) (tateB τ) (tateB_pos τ) k :=
  pullback_tateChart τ k

theorem tateTorusScalarPull_chart (τ : Parameter) (k : Bool × Bool) :
    (tateTorusScalarPull τ).chart k = torusChart (tateA τ) (tateB τ) (tateB_pos τ) k :=
  pullback_tateChart τ k

theorem tateTorusPull_coeff (τ : Parameter) (i j : Bool × Bool) (z : ℂ)
    (hz : z ∈ (((tateTorusPull τ).chart i).symm.trans ((tateTorusPull τ).chart j)).source) :
    (tateTorusPull τ).coeff i j z =
      charExp true (tateDelta τ) (lift (id i) (((tateTorusPull τ).chart i).symm z) -
        lift (id j) (((tateTorusPull τ).chart i).symm z)) := by
  have hz' : z ∈ (transition (tateChart τ) i j).source := by
    have := hz
    change z ∈ (((tateHomeomorph τ).symm.transOpenPartialHomeomorph (tateChart τ i)).symm.trans
      ((tateHomeomorph τ).symm.transOpenPartialHomeomorph (tateChart τ j))).source at this
    rw [pullback_transition_source] at this
    exact this
  rw [tateTorusPull_chart]
  exact tateCommonLine_restrict_inr_coeff_of_mem τ i j hz'

theorem tateTorusScalarPull_coeff (τ : Parameter) (i j : Bool × Bool) (z : ℂ)
    (hz : z ∈ (((tateTorusScalarPull τ).chart i).symm.trans
      ((tateTorusScalarPull τ).chart j)).source) :
    (tateTorusScalarPull τ).coeff i j z =
      charExp false false (lift (id i) (((tateTorusScalarPull τ).chart i).symm z) -
        lift (id j) (((tateTorusScalarPull τ).chart i).symm z)) := by
  have hz' : z ∈ ((tateChart τ i).symm.trans (tateChart τ j)).source := by
    have := hz
    change z ∈ (((tateHomeomorph τ).symm.transOpenPartialHomeomorph (tateChart τ i)).symm.trans
      ((tateHomeomorph τ).symm.transOpenPartialHomeomorph (tateChart τ j))).source at this
    rw [pullback_transition_source] at this
    exact this
  change scalarCoeff (tateChart τ) i j z = _
  rw [scalarCoeff_of_mem (tateChart τ) hz']
  simp [charExp, bit]

/-! ### Spectra -/

/-- The torus data on `FlatTorus`. -/
abbrev tatePullArea (τ : Parameter) := pullbackArea (tateHomeomorph τ).symm (tateTorusLine τ)
  (tateTorusArea τ)
abbrev tatePullMetric (τ : Parameter) := pullbackMetric (tateHomeomorph τ).symm (tateTorusLine τ)
  (tateTorusMetric τ)
abbrev tateScalarPullArea (τ : Parameter) := pullbackArea (tateHomeomorph τ).symm
  (tateTorusScalar τ) (atlasMetricAreaDensity (tateFlatMetric τ))
abbrev tateScalarPullMetric (τ : Parameter) := pullbackMetric (tateHomeomorph τ).symm
  (tateTorusScalar τ) (scalarUnitLineMetric (tateChart τ) (tateFlatMetric τ).cover
    (tateFlatMetric τ).holomorphic)

theorem tatePull_spectrumMatch (τ : Parameter) :
    PositiveSpectrumMatch (tateTorusPull τ) (anyPartition _) (tatePullArea τ) (tatePullMetric τ)
      (torusEigenvalue (tateA τ) (tateB τ) true (tateDelta τ)) 4 :=
  torus_positiveSpectrumMatch (tateA τ) (tateB τ) (tateB_pos τ) true (tateDelta τ) (tateTorusPull τ)
    id (tateTorusPull_chart τ) (tateTorusPull_coeff τ) (anyPartition _) (tatePullArea τ)
    (tatePullMetric τ) (fun _ _ => rfl) (fun _ _ => rfl)

theorem tateScalarPull_spectrumMatch (τ : Parameter) :
    PositiveSpectrumMatch (tateTorusScalarPull τ) (anyPartition _) (tateScalarPullArea τ)
      (tateScalarPullMetric τ) (torusEigenvalue (tateA τ) (tateB τ) false false) 4 :=
  torus_positiveSpectrumMatch (tateA τ) (tateB τ) (tateB_pos τ) false false
    (tateTorusScalarPull τ) id (tateTorusScalarPull_chart τ) (tateTorusScalarPull_coeff τ)
    (anyPartition _) (tateScalarPullArea τ) (tateScalarPullMetric τ) (fun _ _ => rfl)
    (fun _ _ => rfl)

/-! ### No zero modes for a nontrivial flat spin character -/

section TorusZero

variable (a b : ℝ) (hb : 0 < b) (ε δ : Bool)
  (𝔛 : LineAtlas FlatTorus) (idx : 𝔛.ι → Bool × Bool)
  (hchart : ∀ i, 𝔛.chart i = torusChart a b hb (idx i))
  (hcoeff : ∀ i j z, z ∈ ((𝔛.chart i).symm.trans (𝔛.chart j)).source →
    𝔛.coeff i j z = charExp ε δ (lift (idx i) ((𝔛.chart i).symm z) - lift (idx j) ((𝔛.chart i).symm z)))
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (hA : ∀ i z, A.weight i z = 1) (hH : ∀ i z, H.weight i z = 1)

include hchart hcoeff hA hH in
/-- **`h⁰ = 0` on the flat torus for a nontrivial character**: the resolvent eigenvalue `1`
(Laplace eigenvalue `0`) does not occur among the twisted Fourier modes. -/
theorem torus_zeroModes_card_eq_zero (htw : ε = true ∨ δ = true) :
    Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) = 0 := by
  classical
  let ρ : (Fin 2 → ℤ) → ℝ := fun k => (1 + spinHalfIndexEigenvalue a b ε δ k / 4)⁻¹
  have hT : IsSelfAdjoint (complexFibreIntegratedWeakResolvent 𝔛 P A H) :=
    complexFibreIntegratedWeakResolvent_isSelfAdjoint 𝔛 P A H
  have hb' : ∀ k, complexFibreIntegratedWeakResolvent 𝔛 P A H
      (torusModeBasis a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH k) =
        (ρ k : ℂ) • torusModeBasis a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH k := fun k => by
    rw [coe_torusModeBasis]
    exact resolvent_normalizedMode a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH k
  haveI : FiniteDimensional ℂ
      (Module.End.eigenspace (complexFibreIntegratedWeakResolvent 𝔛 P A H).toLinearMap 1) :=
    complexFibreIntegratedResolventEigenspace_finiteDimensional 𝔛 P A H 1 one_ne_zero
  have hcard := finrank_eigenspace_of_hilbertBasis
    (torusModeBasis a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH)
    (complexFibreIntegratedWeakResolvent 𝔛 P A H) hT ρ hb' 1
  haveI hempty : IsEmpty {k // (ρ k : ℂ) = 1} := by
    refine ⟨fun k => ?_⟩
    have h1 : ρ k.val = 1 := by exact_mod_cast k.property
    have h2 : 1 + spinHalfIndexEigenvalue a b ε δ k.val / 4 = 1 := inv_eq_one.mp h1
    have h3 : spinHalfIndexEigenvalue a b ε δ k.val = 0 := by linarith
    exact spinHalfEigenvalue_nontrivial_ne_zero a b hb.ne' ε δ htw (k.val 0) (k.val 1) h3
  rw [Nat.card_of_isEmpty] at hcard
  have hz := complexFibreZeroModeCount_eq_finrank P H A
  unfold complexFibreZeroModeCount at hz
  have h0 : Module.finrank ℂ (complexFibreIntegratedResolventEigenspace 𝔛 P A H 1) = 0 := hcard
  rw [h0, Nat.cast_zero] at hz
  exact_mod_cast hz

end TorusZero

theorem tatePull_zeroModes (τ : Parameter) :
    Nat.card (HeatZetaBridge.ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue
      (tateTorusPull τ) (anyPartition _) (tatePullArea τ) (tatePullMetric τ))) = 0 :=
  torus_zeroModes_card_eq_zero (tateA τ) (tateB τ) (tateB_pos τ) true (tateDelta τ) (tateTorusPull τ)
    id (tateTorusPull_chart τ) (tateTorusPull_coeff τ) (anyPartition _) (tatePullArea τ)
    (tatePullMetric τ) (fun _ _ => rfl) (fun _ _ => rfl) (Or.inl rfl)

/-! ### Codex's data at the flat metric -/

/-- The S-data of J on the Tate fibre with the flat metric, and the flat torus-chart spin data, are
restrictions of one spin line with one flat metric. -/
def tateSpinCommonData (τ : Parameter) :
    CommonAtlasData (𝔛 := tateCommonLine τ) Sum.inl Sum.inr (tateCommonLine_cover_inl τ)
      (tateCommonLine_cover_inr τ) (spinAnalyticArea (tateFiberSpin τ) (tateFlatD τ))
      (spinAnalyticMetric (tateFiberSpin τ) (tateFlatD τ)) (tateTorusArea τ) (tateTorusMetric τ) where
  partition := spinAnalyticPartition (tateSpinCommon τ)
  area := spinAnalyticArea (tateSpinCommon τ) (tateFlatComb τ)
  metric := spinAnalyticMetric (tateSpinCommon τ) (tateFlatComb τ)
  area₁ _ _ _ := rfl
  metric₁ _ _ _ := rfl
  area₂ k _ hz := tateFlatComb_inr τ k hz
  metric₂ k z hz := by
    change 1 / Real.sqrt ((tateFlatComb τ).weight (.inr k) z) = 1
    rw [tateFlatComb_inr τ k hz]
    simp

theorem tateFlat_spin_finrank_common (τ : Parameter) :
    ResolventFinrankMatch (spinLineAtlas (tateFiberSpin τ))
      (spinAnalyticPartition (tateFiberSpin τ))
      (spinAnalyticArea (tateFiberSpin τ) (tateFlatD τ))
      (spinAnalyticMetric (tateFiberSpin τ) (tateFlatD τ))
      (tateTorusLine τ) (anyPartition _) (tateTorusArea τ) (tateTorusMetric τ) :=
  finrankMatch_of_sectionEquiv (CommonAtlasData.energyEquiv _ _ (tateSpinCommonData τ))

theorem tateFlat_spin_finrank_pull (τ : Parameter) :
    ResolventFinrankMatch (tateTorusPull τ) (anyPartition _) (tatePullArea τ) (tatePullMetric τ)
      (tateTorusLine τ) (anyPartition _) (tateTorusArea τ) (tateTorusMetric τ) :=
  finrankMatch_of_sectionEquiv (pullbackEnergySectionEquiv (Φ := (tateHomeomorph τ).symm)
    (𝔜 := tateTorusLine τ) (anyPartition _) (tateTorusArea τ) (tateTorusMetric τ)
    (anyPartition (tateTorusPull τ)) (fun _ _ _ => rfl) (fun _ _ _ => rfl))

theorem tateFlat_spin_finrank (τ : Parameter) :
    ResolventFinrankMatch (spinLineAtlas (tateFiberSpin τ)) (spinAnalyticPartition (tateFiberSpin τ))
      (spinAnalyticArea (tateFiberSpin τ) (tateFlatD τ))
      (spinAnalyticMetric (tateFiberSpin τ) (tateFlatD τ))
      (tateTorusPull τ) (anyPartition _) (tatePullArea τ) (tatePullMetric τ) :=
  fun μ => (tateFlat_spin_finrank_common τ μ).trans (tateFlat_spin_finrank_pull τ μ).symm

/-- **Spin spectrum at the flat metric**: `4 • ∂̄*∂̄` on Codex's spin line has the flat spectrum of
the character `(true, tateDelta τ)`. -/
theorem tateFlat_spinSpectrumMatch (τ : Parameter) :
    PositiveSpectrumMatch (spinLineAtlas (tateFiberSpin τ)) (spinAnalyticPartition (tateFiberSpin τ))
      (spinAnalyticArea (tateFiberSpin τ) (tateFlatD τ))
      (spinAnalyticMetric (tateFiberSpin τ) (tateFlatD τ))
      (torusEigenvalue (tateA τ) (tateB τ) true (tateDelta τ)) 4 :=
  positiveSpectrumMatch_of_finrankMatch (tateFlat_spin_finrank τ) (tatePull_spectrumMatch τ)

/-- **`h⁰(S) = 0` at the flat metric.** -/
theorem tateFlat_spin_zeroModes (τ : Parameter) :
    Nat.card (HeatZetaBridge.ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue
      (spinLineAtlas (tateFiberSpin τ)) (spinAnalyticPartition (tateFiberSpin τ))
      (spinAnalyticArea (tateFiberSpin τ) (tateFlatD τ))
      (spinAnalyticMetric (tateFiberSpin τ) (tateFlatD τ)))) = 0 :=
  (zeroModes_card_eq _ _ _ _ _ _ _ _ (tateFlat_spin_finrank τ)).trans (tatePull_zeroModes τ)

theorem tateFlat_scalar_finrank_common (τ : Parameter) :
    ResolventFinrankMatch (restrictAtlas (unionScalarAtlas (tateFlatComb τ)) Sum.inl (tateFlatD τ).cover)
      (surfaceScalarPartition (tateDiffAtlas τ)) (surfaceScalarArea (tateDiffAtlas τ) (tateFlatD τ))
      (surfaceScalarMetric (tateDiffAtlas τ))
      (tateTorusScalar τ) (anyPartition _) (atlasMetricAreaDensity (tateFlatMetric τ))
      (scalarUnitLineMetric (tateChart τ) (tateFlatMetric τ).cover (tateFlatMetric τ).holomorphic) :=
  finrankMatch_of_sectionEquiv (CommonAtlasData.energyEquiv _ _
    (scalarCommonAtlasData (tateFlatD τ) (tateFlatMetric τ)
      (tateFlatComb τ) (fun _ _ _ => rfl) (fun k _ hz => tateFlatComb_inr τ k hz)))

theorem tateFlat_scalar_finrank_pull (τ : Parameter) :
    ResolventFinrankMatch (tateTorusScalarPull τ) (anyPartition _) (tateScalarPullArea τ)
      (tateScalarPullMetric τ)
      (tateTorusScalar τ) (anyPartition _) (atlasMetricAreaDensity (tateFlatMetric τ))
      (scalarUnitLineMetric (tateChart τ) (tateFlatMetric τ).cover (tateFlatMetric τ).holomorphic) :=
  finrankMatch_of_sectionEquiv (pullbackEnergySectionEquiv (Φ := (tateHomeomorph τ).symm)
    (𝔜 := tateTorusScalar τ) (anyPartition _) (atlasMetricAreaDensity (tateFlatMetric τ))
    (scalarUnitLineMetric (tateChart τ) (tateFlatMetric τ).cover (tateFlatMetric τ).holomorphic)
    (anyPartition (tateTorusScalarPull τ)) (fun _ _ _ => rfl) (fun _ _ _ => rfl))

set_option maxHeartbeats 2000000 in
theorem tateFlat_scalar_finrank (τ : Parameter) :
    ResolventFinrankMatch (surfaceScalarAtlas (tateDiffAtlas τ))
      (surfaceScalarPartition (tateDiffAtlas τ)) (surfaceScalarArea (tateDiffAtlas τ) (tateFlatD τ))
      (surfaceScalarMetric (tateDiffAtlas τ))
      (tateTorusScalarPull τ) (anyPartition _) (tateScalarPullArea τ) (tateScalarPullMetric τ) :=
  fun μ => (tateFlat_scalar_finrank_common τ μ).trans (tateFlat_scalar_finrank_pull τ μ).symm

/-- **Scalar spectrum at the flat metric.** -/
theorem tateFlat_scalarSpectrumMatch (τ : Parameter) :
    PositiveSpectrumMatch (surfaceScalarAtlas (tateDiffAtlas τ))
      (surfaceScalarPartition (tateDiffAtlas τ)) (surfaceScalarArea (tateDiffAtlas τ) (tateFlatD τ))
      (surfaceScalarMetric (tateDiffAtlas τ))
      (torusEigenvalue (tateA τ) (tateB τ) false false) 4 :=
  positiveSpectrumMatch_of_finrankMatch (tateFlat_scalar_finrank τ) (tateScalarPull_spectrumMatch τ)

/-- The marked period matrix `Ω = (τ′)` and the characteristic of the Tate spin kind. -/
abbrev tateOmega (τ : Parameter) : Matrix (Fin 1) (Fin 1) ℂ :=
  !![ArithCoh.Jorgenson.ForwardElliptic.originalEllipticTau (tateA τ) (tateB τ)]

theorem tateOmega_eq (τ : Parameter) : tateOmega τ = !![tatePeriod τ] := by
  rw [tatePeriod_eq]; rfl

abbrev tateCharA (τ : Parameter) : Fin 1 → ℝ := fun _ => (genusOneSpinCharacteristic (tateSpinKind τ)).1
abbrev tateCharB (τ : Parameter) : Fin 1 → ℝ := fun _ => (genusOneSpinCharacteristic (tateSpinKind τ)).2

/-- **C1′ at the flat metric.** J of the Tate fibre with Codex's spin line, the flat metric,
`Ω = (τ′)` and the characteristic of `tateSpinKind τ` vanishes. -/
theorem tateFlat_surfacePaperJ_eq_zero (τ : Parameter) :
    surfacePaperJ (tateDiffAtlas τ) (tateFiberSpin τ) (tateFlatD τ) (tateOmega τ)
      (tateCharA τ) (tateCharB τ) = 0 := by
  have hS : PositiveSpectrumMatch (spinLineAtlas (tateFiberSpin τ))
      (spinAnalyticPartition (tateFiberSpin τ)) (spinAnalyticArea (tateFiberSpin τ) (tateFlatD τ))
      (spinAnalyticMetric (tateFiberSpin τ) (tateFlatD τ))
      (torusEigenvalue (tateA τ) (tateB τ) (spinCoverEpsilon (tateSpinKind τ))
        (spinCoverDelta (tateSpinKind τ))) 4 := by
    rw [tateSpinKind_epsilon, tateSpinKind_delta]
    exact tateFlat_spinSpectrumMatch τ
  exact (paperJ_torus_of_spectrum _ _ _ _ _ _ _ _ (tateA τ) (tateB τ) (tateB_pos τ) (tateSpinKind τ)
    (tateFlat_scalarSpectrumMatch τ) hS).2.1

end ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
