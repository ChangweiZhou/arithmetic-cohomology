import RequestProject.Archimedean.ComplexFibreSmoothScalarAdjointDomain
import RequestProject.Archimedean.ComplexFibreSmoothScalarFormalAdjoint
import RequestProject.Archimedean.ComplexFibreIntrinsicHolomorphicFormPairing
import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacian
import RequestProject.Archimedean.ChartScalarAdjointCovariance
import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance

/-! # MBerg step (4a): global Stokes on `X_σ` for `∂ f` against holomorphic forms

For a global smooth scalar `s` and a holomorphic one-form `ω`,
`⟪∂̄ s, conj ω⟫ = Σ_i ∫ ρ_i · conj(∂̄ s_i) · conj ω_i = 0`.
This is the Stokes theorem `∫_X ∂(f conj om) = 0` (with `f = conj s`) in the form we need.

Proof, reusing the built Dolbeault theory instead of a new Stokes argument: the built formal
adjoint `∂̄*` satisfies `⟪∂̄ s, η⟫ = ⟪s, ∂̄* η⟫` for every coherent smooth `(0,1)`-form `η`
(`complexFibreScalarDbarAdjoint_graph_ofSmooth`), and `∂̄* (conj om) = -A⁻¹ ∂(conj ω_i) = 0`
because `conj ω_i` is anti-holomorphic (`arakelovFormalAdjoint_conj_eq_zero`).

Also: `arakelovSmoothScalarOfCharts` builds a global smooth scalar from a function on points
whose chart representatives are smooth on every frame-chart target.

No new Stokes or residue file from MDol was available under RequestProject/Archimedean when this
was written (only the local `complexFibreRR_cauchyPompeiu` in ComplexFibreAnalyticRRLocal, which
the hole-cut step uses); this file is therefore the minimal global step, built on the existing
adjoint identity.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set
open ArithCoh.Curves
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Φ" => complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
local notation "u" => complexFibreCanonicalUnitCoefficient C σ hSmooth

local instance arakelovBStokesTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance arakelovBStokesMeasurableSpace : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance arakelovBStokesBorelSpace : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

/-! ### Global smooth scalars from smooth chart representatives -/

section OfCharts


/-- Chartwise smoothness on the frame charts gives manifold smoothness. -/
theorem arakelovContMDiff_of_charts (G : ComplexRationalPoint C σ → ℂ)
    (hG : ∀ i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf),
      ContDiffOn ℝ ∞ (fun z => G ((Φ i).symm z)) (Φ i).target) :
    letI := complexFibreChartedSpace C σ hSmooth
    ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ G := by
  letI := complexFibreChartedSpace C σ hSmooth
  intro p
  let i := complexFibreCanonicalUnitFrameChart C σ p
  let φ := Φ i
  have hp : p ∈ φ.source := complexFibreLineFrameChart_mem_source C σ hSmooth O i
  have hFpoint : ContDiffAt ℝ ∞ (fun z => G (φ.symm z)) (φ p) :=
    (hG i).contDiffAt (φ.open_target.mem_nhds (φ.map_source hp))
  have hlocal : G =ᶠ[𝓝 p] (fun q => G (φ.symm (φ q))) := by
    filter_upwards [φ.open_source.mem_nhds hp] with q hq
    rw [φ.left_inv hq]
  have hcont : ContinuousAt G p :=
    ((hFpoint.continuousAt.comp (φ.continuousAt hp))).congr_of_eventuallyEq hlocal
  refine (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
    (I' := modelWithCornersSelf ℝ ℂ)).mpr ⟨hcont, ?_⟩
  change ContDiffWithinAt ℝ ∞ (G ∘ φ.symm) (Set.range (id : ℂ → ℂ)) (φ p)
  exact hFpoint.contDiffWithinAt

/-- The global smooth scalar with chart representatives `G ∘ φ_i⁻¹`. -/
def arakelovSmoothScalarOfCharts (G : ComplexRationalPoint C σ → ℂ)
    (hG : ∀ i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf),
      ContDiffOn ℝ ∞ (fun z => G ((Φ i).symm z)) (Φ i).target) : complexFibreSmoothScalarSubmodule C σ hSmooth :=
  ⟨G, arakelovContMDiff_of_charts C σ hSmooth G hG⟩

theorem arakelovSmoothScalarOfCharts_val (G : ComplexRationalPoint C σ → ℂ)
    (hG : ∀ i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf),
      ContDiffOn ℝ ∞ (fun z => G ((Φ i).symm z)) (Φ i).target) (p : ComplexRationalPoint C σ) :
    (arakelovSmoothScalarOfCharts C σ hSmooth G hG).val p = G p := rfl

end OfCharts

/-! ### `∂̄* (conj om) = 0` and the global Stokes identity -/

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- The formal adjoint kills conjugates of holomorphic one-forms. -/
theorem arakelovFormalAdjoint_conj_eq_zero (om : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) :
    complexFibreSmoothScalarFormalAdjoint C σ hSmooth A
      (complexFibreHolomorphicOneFormConjugate C σ hSmooth om) = 0 := by
  apply Subtype.ext
  funext p
  let i := complexFibreCanonicalUnitFrameChart C σ p
  have hp : p ∈ (Φ i).source := complexFibreLineFrameChart_mem_source C σ hSmooth O i
  have hz : (Φ i) p ∈ (Φ i).target := (Φ i).map_source hp
  have h := complexFibreSmoothScalarFormalAdjoint_in_chart C σ hSmooth A
    (complexFibreHolomorphicOneFormConjugate C σ hSmooth om) i ((Φ i) p) hz
  change (complexFibreSmoothScalarFormalAdjoint C σ hSmooth A
      (complexFibreHolomorphicOneFormConjugate C σ hSmooth om)).val ((Φ i).symm ((Φ i) p)) = _ at h
  rw [(Φ i).left_inv hp] at h
  rw [h]
  unfold complexFibreScalarFormalAdjointCoefficient
  have hcoef : complexFibreOriginalScalarFormCoefficient C σ hSmooth
      (complexFibreHolomorphicOneFormConjugate C σ hSmooth om) i = fun z => star (om.val i z) := by
    funext z
    rw [complexFibreHolomorphicOneFormConjugate_coefficient]
    rfl
  have homa : AnalyticAt ℂ (om.val i) ((Φ i) p) := om.property.1 i _ hz
  have homd : DifferentiableAt ℝ (fun z => star (om.val i z)) ((Φ i) p) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp _
      (homa.differentiableAt.hasDerivAt.complexToReal_fderiv)).differentiableAt
  rw [hcoef, localDpartial_eq_star_localDbar_star homd]
  simp only [star_star]
  rw [localDbar_of_hasDerivAt homa.differentiableAt.hasDerivAt, star_zero, mul_zero]
  rfl

include A in
/-- **Global Stokes against holomorphic forms:** `⟪∂̄ s, conj ω⟫ = 0`. -/
theorem arakelovScalarPairing_dbar_conj_eq_zero (s : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (om : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) :
    complexFibreIntegratedScalarFormPairing C σ hSmooth P (complexFibreGlobalScalarDbar C σ hSmooth s)
      (complexFibreHolomorphicOneFormConjugate C σ hSmooth om) = 0 := by
  set η := complexFibreHolomorphicOneFormConjugate C σ hSmooth om
  have hg := complexFibreScalarDbarAdjoint_graph_ofSmooth C σ hSmooth P A η
  change (complexFibreSmoothScalarFormToL2 C σ hSmooth P η,
    complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
      (complexFibreSmoothScalarFormalAdjoint C σ hSmooth A η)) ∈
      (complexFibreScalarClosedDbar C σ hSmooth P A).adjoint.graph at hg
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint
      (complexFibreScalarClosedDbar_denseDomain C σ hSmooth P A),
    Submodule.mem_adjoint_iff] at hg
  have hf : (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A s,
      complexFibreSmoothScalarFormToL2 C σ hSmooth P (complexFibreGlobalScalarDbar C σ hSmooth s)) ∈
      (complexFibreScalarClosedDbar C σ hSmooth P A).graph := by
    rw [complexFibreScalarClosedDbar_graph]
    exact complexFibreScalarDbarProductGraph_smooth C σ hSmooth P A s
  have h := (sub_eq_zero.mp (hg _ _ hf)).symm
  rw [complexFibreSmoothScalarFormToL2_inner, arakelovFormalAdjoint_conj_eq_zero C σ hSmooth A om,
    map_zero, inner_zero_right] at h
  exact h.symm

end ArithCoh.Faltings.RiemannRochConstruction
