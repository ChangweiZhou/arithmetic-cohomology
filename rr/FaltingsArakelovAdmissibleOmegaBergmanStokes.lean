import RequestProject.Archimedean.ComplexFibreSmoothScalarAdjointDomain
import RequestProject.Archimedean.ComplexFibreSmoothScalarFormalAdjoint
import RequestProject.Archimedean.ComplexFibreIntrinsicHolomorphicFormPairing
import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacian
import RequestProject.Archimedean.ChartScalarAdjointCovariance
import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance

/-! # MBerg step (4a): global Stokes on `X_σ` for `∂ f` against holomorphic forms

For a global smooth scalar `s` and a holomorphic one-form `ω`,
`⟪∂̄ s, conj ω⟫ = Σ_i ∫ ρ_i · conj(∂̄ s_i) · conj ω_i = 0`.
This is the Stokes theorem `∫_X ∂(f conj ω) = 0` (with `f = conj s`) in the form we need.

Proof, reusing the built Dolbeault theory instead of a new Stokes argument: the built formal
adjoint `∂̄*` satisfies `⟪∂̄ s, η⟫ = ⟪s, ∂̄* η⟫` for every coherent smooth `(0,1)`-form `η`
(`complexFibreScalarDbarAdjoint_graph_ofSmooth`), and `∂̄* (conj ω) = -A⁻¹ ∂(conj ω_i) = 0`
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

variable (G : ComplexRationalPoint C σ → ℂ)
  (hG : ∀ i : ComplexFibreLineFrameChartIndex C σ O,
    ContDiffOn ℝ ∞ (fun z => G ((Φ i).symm z)) (Φ i).target)

/-- The unit-line coefficients of `G`. -/
def arakelovUnitCoreOfCharts : complexFibreSmoothLineZeroSubmodule C σ hSmooth O := by
  refine ⟨fun i z => u i z.val * G ((Φ i).symm z.val), ?_⟩
  constructor
  · intro i
    refine ⟨fun z => u i z * G ((Φ i).symm z), ?_, fun _ => rfl⟩
    exact (((complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i).contDiffOn_of_completeSpace
      (n := ∞)).restrict_scalars ℝ).mul (hG i)
  · intro i j z hz
    change u i z * G ((Φ i).symm z) = complexFibreLineFrameCoefficient C σ hSmooth O i j z *
      (u j (((Φ i).symm.trans (Φ j)) z) * G ((Φ j).symm (((Φ i).symm.trans (Φ j)) z)))
    have hs : (Φ j).symm (((Φ i).symm.trans (Φ j)) z) = (Φ i).symm z := (Φ j).left_inv hz.2
    rw [hs, complexFibreCanonicalUnitCoefficient_overlap C σ hSmooth i j z hz, mul_assoc]

/-- The global smooth scalar with chart representatives `G ∘ φ_i⁻¹`. -/
def arakelovSmoothScalarOfCharts : complexFibreSmoothScalarSubmodule C σ hSmooth :=
  complexFibreUnitCoreToScalar C σ hSmooth (arakelovUnitCoreOfCharts C σ hSmooth G hG)

theorem arakelovSmoothScalarOfCharts_inChart (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (Φ i).target) :
    (arakelovSmoothScalarOfCharts C σ hSmooth G hG).val ((Φ i).symm z) = G ((Φ i).symm z) := by
  have h := congrArg (fun s : complexFibreSmoothLineZeroSubmodule C σ hSmooth O =>
    s.val i ⟨z, hz⟩) (complexFibreUnitCoreToScalar_rightInverse C σ hSmooth
      (arakelovUnitCoreOfCharts C σ hSmooth G hG))
  change u i z * complexFibreScalarInChart C σ hSmooth
      (arakelovSmoothScalarOfCharts C σ hSmooth G hG).val i.center z =
    u i z * G ((Φ i).symm z) at h
  exact mul_left_cancel₀ (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i z hz) h

theorem arakelovSmoothScalarOfCharts_val (p : ComplexRationalPoint C σ) :
    (arakelovSmoothScalarOfCharts C σ hSmooth G hG).val p = G p := by
  let i := complexFibreCanonicalUnitFrameChart C σ p
  have hp : p ∈ (Φ i).source := complexFibreLineFrameChart_mem_source C σ hSmooth O i
  have h := arakelovSmoothScalarOfCharts_inChart C σ hSmooth G hG i ((Φ i) p) ((Φ i).map_source hp)
  rwa [(Φ i).left_inv hp] at h

end OfCharts

/-! ### `∂̄* (conj ω) = 0` and the global Stokes identity -/

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- The formal adjoint kills conjugates of holomorphic one-forms. -/
theorem arakelovFormalAdjoint_conj_eq_zero (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) :
    complexFibreSmoothScalarFormalAdjoint C σ hSmooth A
      (complexFibreHolomorphicOneFormConjugate C σ hSmooth ω) = 0 := by
  apply Subtype.ext
  funext p
  let i := complexFibreCanonicalUnitFrameChart C σ p
  have hp : p ∈ (Φ i).source := complexFibreLineFrameChart_mem_source C σ hSmooth O i
  have hz : (Φ i) p ∈ (Φ i).target := (Φ i).map_source hp
  have h := complexFibreSmoothScalarFormalAdjoint_in_chart C σ hSmooth A
    (complexFibreHolomorphicOneFormConjugate C σ hSmooth ω) i ((Φ i) p) hz
  change (complexFibreSmoothScalarFormalAdjoint C σ hSmooth A
      (complexFibreHolomorphicOneFormConjugate C σ hSmooth ω)).val ((Φ i).symm ((Φ i) p)) = _ at h
  rw [(Φ i).left_inv hp] at h
  rw [h]
  unfold complexFibreScalarFormalAdjointCoefficient
  have hcoef : complexFibreOriginalScalarFormCoefficient C σ hSmooth
      (complexFibreHolomorphicOneFormConjugate C σ hSmooth ω) i = fun z => star (ω.val i z) := by
    funext z
    rw [complexFibreHolomorphicOneFormConjugate_coefficient]
    rfl
  have hωa : AnalyticAt ℂ (ω.val i) ((Φ i) p) := ω.property.1 i _ hz
  have hωd : DifferentiableAt ℝ (fun z => star (ω.val i z)) ((Φ i) p) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp _
      (hωa.differentiableAt.hasDerivAt.complexToReal_fderiv)).differentiableAt
  rw [hcoef, localDpartial_eq_star_localDbar_star hωd]
  simp only [star_star]
  rw [localDbar_of_hasDerivAt hωa.differentiableAt.hasDerivAt, star_zero, mul_zero]
  rfl

/-- **Global Stokes against holomorphic forms:** `⟪∂̄ s, conj ω⟫ = 0`. -/
theorem arakelovScalarPairing_dbar_conj_eq_zero (s : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) :
    complexFibreIntegratedScalarFormPairing C σ hSmooth P (complexFibreGlobalScalarDbar C σ hSmooth s)
      (complexFibreHolomorphicOneFormConjugate C σ hSmooth ω) = 0 := by
  set η := complexFibreHolomorphicOneFormConjugate C σ hSmooth ω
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
  rw [complexFibreSmoothScalarFormToL2_inner, arakelovFormalAdjoint_conj_eq_zero C σ hSmooth A ω,
    map_zero, inner_zero_right] at h
  exact h

end ArithCoh.Faltings.RiemannRochConstruction
