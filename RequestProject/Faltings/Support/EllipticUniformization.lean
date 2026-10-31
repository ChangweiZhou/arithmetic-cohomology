module

public import RequestProject.Faltings.Support.EllipticUniformizationCover
public import RequestProject.Faltings.Elliptic.FibreTorusMeasure
public import RequestProject.Theta.Surface.CupUnimodular
public import RequestProject.Archimedean.ComplexFibreMittagLeffler
public import RequestProject.Archimedean.ComplexFibreArakelovGenusTheta

/-!
# `FaltingsEllipticFibreUniformization` for every genus-one `X_σ` (item 2, M20d)

For a connected complex fibre `X_σ` of analytic genus one we construct
`FaltingsEllipticFibreUniformization C σ hSmooth μ_Ar` with `μ_Ar` the Arakelov area density
(`complexFibreArakelovAreaDensity`):

* (a) the holomorphic one-forms are one-dimensional and base-point free
  (`complexFibreCanonicalBasePointFreeness_holds`), so the A-normalised form `ω` of a rank-one
  non-degenerate chain marking (`nonempty_nondegChainMarking_xSigma`) has no zero in any frame
  chart (`ellipticUnifXSigma_form_ne_zero`);
* (b)–(d) `EllipticUniformizationCover`: Abel–Jacobi is a covering `X_σ → ℂ/⟨1, τ⟩`, its lift
  `coord : ℂ → X_σ` is surjective with kernel exactly `⟨1, τ⟩` (degree one from the marking loops)
  and `φᵢ ∘ coord` is holomorphic with derivative `ωᵢ⁻¹` in every frame chart;
* (e) at genus one `μ_Ar = K |ω|²` in every chart (`ellipticUnifXSigma_arakelovWeight_eq`), so
  `μ_Ar,i(φᵢ(coord u)) · |(φᵢ ∘ coord)′(u)|² = K` is constant (`flat`).

Main results: `faltingsEllipticFibreUniformizationOfGenusOne` (the value) and
`nonempty_faltingsEllipticFibreUniformization`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Filter Topology
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.Faltings.Elliptic
open ArithCoh.Jorgenson.Surface

namespace ArithCoh.Faltings.Support

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance ellipticUnifXSigmaTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance ellipticUnifXSigmaCompact : CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance ellipticUnifXSigmaT2 : T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

/-- The finite frame partition used for the marking (any partition would do). -/
abbrev ellipticUnifXSigmaPartition :
    ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) :=
  complexFibreCanonicalUnitPartition C σ hSmooth

/-- The partition atlas `S` of `X_σ`. -/
abbrev ellipticUnifXSigmaAtlas : FiniteHolAtlas (ComplexRationalPoint C σ) :=
  complexFibrePartitionHolAtlas C σ hSmooth (ellipticUnifXSigmaPartition C σ hSmooth)

variable {C σ hSmooth}

theorem ellipticUnifXSigma_nonempty (hg : complexFibreAnalyticGenus C σ hSmooth = 1) :
    Nonempty (ComplexRationalPoint C σ) :=
  complexRationalPoint_nonempty_of_genus_pos C σ hSmooth (by rw [hg]; exact one_pos)

theorem ellipticUnifXSigma_genus (hg : complexFibreAnalyticGenus C σ hSmooth = 1) :
    genus (ellipticUnifXSigmaAtlas C σ hSmooth) = 1 := by
  rw [← complexFibreAnalyticGenus_eq_theta_genus, hg]

section Main

variable [PreconnectedSpace (ComplexRationalPoint C σ)]
  (hg : complexFibreAnalyticGenus C σ hSmooth = 1)

/-- A rank-one non-degenerate chain marking of `X_σ`. -/
def ellipticUnifXSigmaMarking :
    NondegChainMarking (ellipticUnifXSigmaAtlas C σ hSmooth) (Fin 1) :=
  haveI := ellipticUnifXSigma_nonempty hg
  Classical.choice (nonempty_nondegChainMarking_xSigma ‹_›
    (by rw [Fintype.card_fin, ellipticUnifXSigma_genus hg]))

/-- The normalised form `ω` as an actual holomorphic one-form on all frame charts. -/
def ellipticUnifXSigmaForm : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth :=
  complexFibrePartitionExtForm C σ hSmooth (ellipticUnifXSigmaPartition C σ hSmooth)
    (ellipticUnifForm (ellipticUnifXSigmaMarking hg))

theorem ellipticUnifXSigmaForm_val (k : (ellipticUnifXSigmaPartition C σ hSmooth).frames)
    (z : ℂ) :
    (ellipticUnifXSigmaForm hg).val k.val z =
      (ellipticUnifForm (ellipticUnifXSigmaMarking hg)).1 k z := by
  set η := ellipticUnifForm (ellipticUnifXSigmaMarking hg)
  change complexFibrePartitionExtFun C σ hSmooth _ η k.val z = _
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) k.val).target
  · have hi := (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) k.val).map_target hz
    rw [complexFibrePartitionExtFun_eq C σ hSmooth _ η k.val hz hi,
      complexFibrePartitionExtVal,
      complexFibreFrameTransition_deriv_self C σ hSmooth _ k.val hz, mul_one]
    have hself : ((complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) k.val).symm.trans
        (complexFibreLineFrameChart C σ hSmooth
          (SheafOfModules.unit C.X.ringCatSheaf) k.val)) z = z :=
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k.val).right_inv hz
    rw [hself]
  · rw [complexFibrePartitionExtFun, if_neg hz]
    exact (η.2.2.1 k z hz).symm

/-! ### (a) The normalised form has no zeros -/

theorem ellipticUnifXSigmaForm_ne_zero : ellipticUnifXSigmaForm hg ≠ 0 := by
  intro h0
  have hA := ellipticUnif_aPeriod (m := ellipticUnifXSigmaMarking hg)
  have hη : ellipticUnifForm (ellipticUnifXSigmaMarking hg) = 0 := by
    refine Subtype.ext (funext fun k => funext fun z => ?_)
    rw [← ellipticUnifXSigmaForm_val, h0]
    rfl
  rw [hη, map_zero] at hA
  exact zero_ne_one hA

/-- At genus one every holomorphic one-form is a multiple of `ω`. -/
theorem ellipticUnifXSigma_forms_eq_smul (w : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) :
    ∃ c : ℂ, w = c • ellipticUnifXSigmaForm hg := by
  have h1 : Module.finrank ℂ (ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) = 1 := hg
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ (ellipticUnifXSigmaForm_ne_zero hg)).1 h1 w
  exact ⟨c, hc.symm⟩

/-- **`ω` has no zero in any frame chart** (base-point-freeness at genus one). -/
theorem ellipticUnifXSigmaForm_val_ne_zero
    (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i).target) :
    (ellipticUnifXSigmaForm hg).val i z ≠ 0 := by
  have hbpf := complexFibreCanonicalBasePointFreeness_holds C σ hSmooth (by rw [hg]; exact one_pos)
  obtain ⟨w, hw⟩ := complexFibreHolomorphicOneFormsBasePointFree_chart C σ hSmooth hbpf i hz
  obtain ⟨c, rfl⟩ := ellipticUnifXSigma_forms_eq_smul hg w
  intro h0
  apply hw
  change c * (ellipticUnifXSigmaForm hg).val i z = 0
  rw [h0, mul_zero]

theorem ellipticUnifXSigma_nonvanishing :
    EllipticUnifFormNonvanishing (ellipticUnifXSigmaMarking hg) := fun k z hz => by
  rw [← ellipticUnifXSigmaForm_val]
  exact ellipticUnifXSigmaForm_val_ne_zero hg k.val hz

/-! ### (b)–(d) The coordinate -/

/-- **The uniformizing coordinate** `coord : ℂ → X_σ`. -/
def ellipticUnifXSigmaCoord : ℂ → ComplexRationalPoint C σ :=
  ellipticUnifCoord (ellipticUnifXSigma_nonvanishing hg) (ellipticUnifXSigma_nonempty hg).some

/-- In every frame chart, `φᵢ ∘ coord` is holomorphic near `u` with derivative `ωᵢ⁻¹`. -/
theorem ellipticUnifXSigma_chart
    (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) {u : ℂ}
    (hu : ellipticUnifXSigmaCoord hg u ∈ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i).source) :
    HasDerivAt (fun v => complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) i (ellipticUnifXSigmaCoord hg v))
      ((ellipticUnifXSigmaForm hg).val i (complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) i (ellipticUnifXSigmaCoord hg u)))⁻¹ u ∧
    AnalyticAt ℂ (fun v => complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) i (ellipticUnifXSigmaCoord hg v)) u := by
  set φ := complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
  set coord := ellipticUnifXSigmaCoord hg
  set hω := ellipticUnifXSigma_nonvanishing hg
  set p₀ := (ellipticUnifXSigma_nonempty hg).some
  have hcont : Continuous coord := ellipticUnifCoord_continuous hω p₀
  obtain ⟨k, hkP, hk⟩ := (ellipticUnifXSigmaPartition C σ hSmooth).cover (coord u)
  let kk : (ellipticUnifXSigmaAtlas C σ hSmooth).ι := ⟨k, hkP⟩
  have hk' : ellipticUnifCoord hω p₀ u ∈ ((ellipticUnifXSigmaAtlas C σ hSmooth).chart kk).source :=
    hk
  have hev := ellipticUnifCoord_chart_hasDerivAt hω p₀ kk hk'
  have han := ellipticUnifCoord_chart_analyticAt hω p₀ kk hk'
  set T := (φ k).symm.trans (φ i)
  set y := φ k (coord u)
  have hyT : y ∈ T.source := by
    refine ⟨(φ k).map_source hk, ?_⟩
    change (φ k).symm (φ k (coord u)) ∈ (φ i).source
    rw [(φ k).left_inv hk]
    exact hu
  have hTan : AnalyticAt ℂ T y :=
    complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth _ k i y hyT
  have heq : (fun v => T (φ k (coord v))) =ᶠ[𝓝 u] fun v => φ i (coord v) := by
    have ho : IsOpen (coord ⁻¹' ((φ k).source ∩ (φ i).source)) :=
      ((φ k).open_source.inter (φ i).open_source).preimage hcont
    filter_upwards [ho.mem_nhds ⟨hk, hu⟩] with v hv
    change φ i ((φ k).symm (φ k (coord v))) = φ i (coord v)
    rw [(φ k).left_inv hv.1]
  have han' : AnalyticAt ℂ (fun v => φ k (coord v)) u := han
  refine ⟨?_, (AnalyticAt.comp (g := T) (f := fun v => φ k (coord v)) hTan han').congr heq⟩
  have hψk := hev.self_of_nhds.2
  have hd := hTan.differentiableAt.hasDerivAt.comp u hψk
  have hd' := hd.congr_of_eventuallyEq heq.symm
  convert hd' using 1
  have htr := (ellipticUnifXSigmaForm hg).property.2.1 k i y hyT
  have hTy : T y = φ i (coord u) := by
    change φ i ((φ k).symm (φ k (coord u))) = _
    rw [(φ k).left_inv hk]
  rw [hTy] at htr
  have hval : (ellipticUnifForm (ellipticUnifXSigmaMarking hg)).1 kk
      (((ellipticUnifXSigmaAtlas C σ hSmooth).chart kk) (ellipticUnifCoord hω p₀ u)) =
      (ellipticUnifXSigmaForm hg).val k y := (ellipticUnifXSigmaForm_val hg kk _).symm
  change _ = deriv T y * ((ellipticUnifForm (ellipticUnifXSigmaMarking hg)).1 kk
      (((ellipticUnifXSigmaAtlas C σ hSmooth).chart kk) (ellipticUnifCoord hω p₀ u)))⁻¹
  rw [hval]
  rw [htr]
  have hT' : deriv T y ≠ 0 :=
    complexFibreFrameTransition_deriv_ne_zero C σ hSmooth _ k i hyT
  have key : ∀ a d : ℂ, d ≠ 0 → a⁻¹ = d * (a * d)⁻¹ := by
    intro a d hd
    by_cases ha : a = 0
    · simp [ha]
    · field_simp
  exact key _ _ hT'

/-! ### (e) The Arakelov density at genus one -/

/-- At genus one, `μ_Ar = K · |ω|²` in every chart, `K > 0`. -/
theorem ellipticUnifXSigma_arakelovWeight_eq :
    ∃ Kc : ℝ, 0 < Kc ∧ ∀ (i : ComplexFibreLineFrameChartIndex C σ
        (SheafOfModules.unit C.X.ringCatSheaf)) (z : ℂ),
      complexFibreArakelovAreaWeight C σ hSmooth i z =
        Kc * Complex.normSq ((ellipticUnifXSigmaForm hg).val i z) := by
  set P := ellipticUnifXSigmaPartition C σ hSmooth
  set e := complexFibreHolomorphicOneFormEnergySectionOfForms C σ hSmooth P
  let b := stdOrthonormalBasis ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P)
  have hc : ∀ a, ∃ c : ℂ, e.symm (b a) = c • ellipticUnifXSigmaForm hg := fun a =>
    ellipticUnifXSigma_forms_eq_smul hg _
  choose c hc using hc
  have hfin : Module.finrank ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P) = 1 :=
    e.finrank_eq.symm.trans hg
  refine ⟨∑ a, Complex.normSq (c a), ?_, fun i z => ?_⟩
  · have a0 : Fin (Module.finrank ℂ
        (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P)) := ⟨0, by rw [hfin]; exact one_pos⟩
    refine Finset.sum_pos' (fun a _ => Complex.normSq_nonneg _) ⟨a0, Finset.mem_univ _, ?_⟩
    rw [Complex.normSq_pos]
    intro h0
    have h1 : ‖b a0‖ = 1 := b.orthonormal.1 a0
    have h2 : b a0 = 0 := by
      have := hc a0
      rw [h0, zero_smul] at this
      exact e.symm.injective (this.trans (map_zero e.symm).symm)
    rw [h2, norm_zero] at h1
    exact zero_ne_one h1
  · rw [complexFibreArakelovAreaWeight_eq_basis C σ hSmooth P b i z, hg]
    simp only [Nat.cast_one, inv_one, one_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := congrArg (fun w : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth =>
      w.val i z) (hc a)
    change (b a).val i z = c a * (ellipticUnifXSigmaForm hg).val i z at h
    change Complex.normSq ((b a).val i z) = _
    rw [h, Complex.normSq_mul]

/-- The density constant `K` (`μ_Ar = K |ω|²`). -/
def ellipticUnifXSigmaDensity : ℝ := (ellipticUnifXSigma_arakelovWeight_eq hg).choose

theorem ellipticUnifXSigmaDensity_pos : 0 < ellipticUnifXSigmaDensity hg :=
  (ellipticUnifXSigma_arakelovWeight_eq hg).choose_spec.1

theorem ellipticUnifXSigma_arakelovWeight
    (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (z : ℂ) :
    complexFibreArakelovAreaWeight C σ hSmooth i z =
      ellipticUnifXSigmaDensity hg * Complex.normSq ((ellipticUnifXSigmaForm hg).val i z) :=
  (ellipticUnifXSigma_arakelovWeight_eq hg).choose_spec.2 i z

/-- **Flatness** of `μ_Ar` in the coordinate. -/
theorem ellipticUnifXSigma_flat
    (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (u : ℂ)
    (hu : ellipticUnifXSigmaCoord hg u ∈ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i).source) :
    complexFibreArakelovAreaWeight C σ hSmooth i (complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) i (ellipticUnifXSigmaCoord hg u)) *
      ‖deriv (fun v => complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) i (ellipticUnifXSigmaCoord hg v)) u‖ ^ 2 =
      ellipticUnifXSigmaDensity hg := by
  rw [ellipticUnifXSigma_arakelovWeight hg, (ellipticUnifXSigma_chart hg i hu).1.deriv,
    Complex.sq_norm, Complex.normSq_inv]
  have hne := ellipticUnifXSigmaForm_val_ne_zero hg i
    ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).map_source hu)
  have hn : Complex.normSq ((ellipticUnifXSigmaForm hg).val i (complexFibreLineFrameChart C σ
      hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i (ellipticUnifXSigmaCoord hg u))) ≠ 0 :=
    (Complex.normSq_pos.2 hne).ne'
  field_simp

end Main

/-! ### The value -/

/-- **Uniformization of a genus-one `X_σ`** with the Arakelov density `μ_Ar`:
`FaltingsEllipticFibreUniformization C σ hSmooth μ_Ar` for every connected `X_σ` of analytic
genus one (any proof `hbpf` of base-point-freeness; one exists by
`complexFibreCanonicalBasePointFreeness_holds`). -/
def faltingsEllipticFibreUniformizationOfGenusOne
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    (hg : complexFibreAnalyticGenus C σ hSmooth = 1)
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C σ hSmooth) :
    FaltingsEllipticFibreUniformization C σ hSmooth
      (complexFibreArakelovAreaDensity C σ hSmooth hbpf) :=
  haveI := hConnected
  { τ := ellipticUnifTau (ellipticUnifXSigmaMarking hg)
    im_pos := ellipticUnifTau_im_pos _
    coord := ellipticUnifXSigmaCoord hg
    coord_continuous := ellipticUnifCoord_continuous _ _
    coord_surjective := ellipticUnifCoord_surjective _ _
    coord_eq_iff := ellipticUnifCoord_eq_iff _ _
    chart_analytic := fun i _ hu => (ellipticUnifXSigma_chart hg i hu).2
    density := ellipticUnifXSigmaDensity hg
    density_pos := ellipticUnifXSigmaDensity_pos hg
    flat := fun i u hu => ellipticUnifXSigma_flat hg i u hu }

theorem nonempty_faltingsEllipticFibreUniformization
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    (hg : complexFibreAnalyticGenus C σ hSmooth = 1)
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C σ hSmooth) :
    Nonempty (FaltingsEllipticFibreUniformization C σ hSmooth
      (complexFibreArakelovAreaDensity C σ hSmooth hbpf)) :=
  ⟨faltingsEllipticFibreUniformizationOfGenusOne hConnected hg hbpf⟩

/-- The same for the packaged density `complexFibreArakelovAreaDensityOfGenusPos`. -/
theorem nonempty_faltingsEllipticFibreUniformization_ofGenusPos
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    (hg : complexFibreAnalyticGenus C σ hSmooth = 1)
    (hg0 : 0 < complexFibreAnalyticGenus C σ hSmooth)
    (hBPF : ComplexFibreCanonicalBasePointFreeness C σ hSmooth) :
    Nonempty (FaltingsEllipticFibreUniformization C σ hSmooth
      (complexFibreArakelovAreaDensityOfGenusPos C σ hSmooth hg0 hBPF)) :=
  nonempty_faltingsEllipticFibreUniformization hConnected hg (hBPF hg0)

end ArithCoh.Faltings.Support
