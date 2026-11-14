module

public import RequestProject.Jorgenson.Surface.AtlasPort.LineOneL2Hilbert
public import RequestProject.Jorgenson.Surface.AtlasPort.LineL2Completion

/-!
# The integrated completion of all actual smooth line-valued (0,1)-forms

The existing degree-one Hilbert completion is identified with the current
open-smooth form space at the top open by its coefficient-preserving linear
equivalence. Its pairing is exactly the finite sum of the partition-weighted
Hermitian coefficient integrals. There is no area-density factor in degree one.

The original global dbar embeds into this completion with squared norm exactly
`complexFibreIntegratedDbarEnergy`. Its domain is the same smooth energy-section
type used by the current degree-zero `ComplexFibreLineL2` completion. This does
not assert that dbar is bounded on L2 or has already been closed there.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped InnerProductSpace ComplexConjugate

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


/-- The original coefficient of any actual smooth (0,1)-form, extended by zero
outside its chart target. -/
def complexFibreOriginalFormCoefficient
    (ω : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target then
    ω.val i ⟨z, hz, mem_univ _⟩ 1 else 0

/-- The actual top-open comparison preserves every original form value. -/
theorem complexFibreOpenLineOneTopEquiv_coefficient
    (ω : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) (v : ℂ) :
    (complexFibreOpenLineOneTopEquiv 𝔛 ω).val i ⟨z, hz⟩ v =
      ω.val i ⟨z, hz, mem_univ _⟩ v := rfl

/-- On dbar the all-form coefficient is the already accepted original dbar
coefficient, including its zero extension. -/
theorem complexFibreOriginalFormCoefficient_dbar
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) (z : ℂ) :
    complexFibreOriginalFormCoefficient 𝔛
      (complexFibreOpenLineDbar 𝔛 ⊤ f) i z =
      complexFibreOriginalLineDbarCoefficient 𝔛 f i z := rfl

variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- Literal supported Hermitian density for arbitrary actual smooth one-forms. -/
def complexFibreSupportedFormPairingDensity
    (ω η : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    (i : P.frames) (z : ℂ) : ℂ :=
  (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) *
    ((H.weight i.val z : ℂ) *
      conj (complexFibreOriginalFormCoefficient 𝔛 ω i.val z) *
      complexFibreOriginalFormCoefficient 𝔛 η i.val z)

/-- The new density is the checked all-one-form density on exactly the same
coefficients, partition and metric. -/
theorem complexFibreSupportedFormPairingDensity_eq_lineOne
    (ω η : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    (i : P.frames) (z : ℂ) :
    complexFibreSupportedFormPairingDensity 𝔛 P H ω η i z =
      complexFibreLineOneL2Density 𝔛 P H
        (complexFibreOpenLineOneTopEquiv 𝔛 ω)
        (complexFibreOpenLineOneTopEquiv 𝔛 η) i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · rw [complexFibreLineOneL2Density_apply 𝔛 P H _ _ i z hz]
    simp only [complexFibreSupportedFormPairingDensity,
      complexFibrePartitionChartWeight_apply 𝔛 P i hz,
      complexFibreOriginalFormCoefficient, dif_pos hz, complexFibreLineMetricPairing,
      complexFibreOpenLineOneTopEquiv_coefficient]
  · rw [complexFibreLineOneL2Density_zero_outside 𝔛 P H _ _ i z hz]
    simp only [complexFibreSupportedFormPairingDensity, complexFibrePartitionChartWeight,
      if_neg hz, Complex.ofReal_zero, zero_mul]

theorem complexFibreSupportedFormPairingDensity_integrable
    (ω η : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) (i : P.frames) :
    Integrable (complexFibreSupportedFormPairingDensity 𝔛 P H ω η i) := by
  have hd : complexFibreSupportedFormPairingDensity 𝔛 P H ω η i =
      complexFibreLineOneL2Density 𝔛 P H
        (complexFibreOpenLineOneTopEquiv 𝔛 ω)
        (complexFibreOpenLineOneTopEquiv 𝔛 η) i :=
    funext (complexFibreSupportedFormPairingDensity_eq_lineOne 𝔛 P H ω η i)
  rw [hd]
  exact complexFibreLineOneL2Density_integrable 𝔛 P H _ _ i

/-- The actual integrated pairing on all smooth top-open (0,1)-forms. -/
def complexFibreIntegratedFormPairing
    (ω η : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) : ℂ :=
  ∑ i : P.frames, ∫ z, complexFibreSupportedFormPairingDensity 𝔛 P H ω η i z

theorem complexFibreIntegratedFormPairing_eq_lineOne
    (ω η : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    complexFibreIntegratedFormPairing 𝔛 P H ω η =
      complexFibreLineOneL2Pairing 𝔛 P H
        (complexFibreOpenLineOneTopEquiv 𝔛 ω)
        (complexFibreOpenLineOneTopEquiv 𝔛 η) := by
  simp only [complexFibreIntegratedFormPairing, complexFibreLineOneL2Pairing,
    complexFibreSupportedFormPairingDensity_eq_lineOne]

/-- The actual degree-one energy contains the partition and metric, with no
area-density factor. -/
def complexFibreIntegratedFormEnergy
    (ω : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) : ℝ :=
  ∑ i : P.frames, ∫ z,
    complexFibrePartitionChartWeight 𝔛 P i z *
      (H.weight i.val z * Complex.normSq
        (complexFibreOriginalFormCoefficient 𝔛 ω i.val z))

theorem complexFibreIntegratedFormPairing_self
    (ω : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    complexFibreIntegratedFormPairing 𝔛 P H ω ω =
      (complexFibreIntegratedFormEnergy 𝔛 P H ω : ℂ) := by
  unfold complexFibreIntegratedFormPairing complexFibreIntegratedFormEnergy
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd : complexFibreSupportedFormPairingDensity 𝔛 P H ω ω i =
      fun z => ((complexFibrePartitionChartWeight 𝔛 P i z *
        (H.weight i.val z * Complex.normSq
          (complexFibreOriginalFormCoefficient 𝔛 ω i.val z)) : ℝ) : ℂ) := by
    funext z
    simp only [complexFibreSupportedFormPairingDensity, Complex.ofReal_mul,
      Complex.normSq_eq_conj_mul_self, mul_assoc]
  rw [hd]
  exact integral_complex_ofReal

theorem complexFibreIntegratedFormPairing_pos
    (ω : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) (hω : ω ≠ 0) :
    0 < (complexFibreIntegratedFormPairing 𝔛 P H ω ω).re := by
  rw [complexFibreIntegratedFormPairing_eq_lineOne]
  apply complexFibreLineOneL2Pairing_pos
  exact fun hz => hω ((complexFibreOpenLineOneTopEquiv 𝔛).injective
    (hz.trans (map_zero (complexFibreOpenLineOneTopEquiv 𝔛)).symm))

/-- The checked pre-Hilbert space, now accessed from all current top-open forms. -/
abbrev ComplexFibreFormEnergySection :=
  ComplexFibreLineOneL2PreHilbert 𝔛 P H

/-- No form is lost or added in the comparison with the pre-Hilbert model. -/
def complexFibreFormEnergySectionOfSmooth :
    complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤ ≃ₗ[ℂ]
      ComplexFibreFormEnergySection 𝔛 P H :=
  (complexFibreOpenLineOneTopEquiv 𝔛).trans
    (complexFibreLineOneL2OfSmooth 𝔛 P H)

/-- The all-form degree-one completion reuses the checked Hilbert space. -/
abbrev ComplexFibreFormL2 := ComplexFibreLineOneL2Hilbert 𝔛 P H

def complexFibreFormL2Embedding :
    ComplexFibreFormEnergySection 𝔛 P H →ₗᵢ[ℂ]
      ComplexFibreFormL2 𝔛 P H :=
  complexFibreLineOneL2ToHilbert 𝔛 P H

/-- The canonical dense linear embedding of every current smooth (0,1)-form. -/
def complexFibreSmoothFormToL2 :
    complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤ →ₗ[ℂ]
      ComplexFibreFormL2 𝔛 P H :=
  (complexFibreFormL2Embedding 𝔛 P H).toLinearMap.comp
    (complexFibreFormEnergySectionOfSmooth 𝔛 P H).toLinearMap

theorem complexFibreSmoothFormToL2_injective :
    Function.Injective (complexFibreSmoothFormToL2 𝔛 P H) :=
  (complexFibreFormL2Embedding 𝔛 P H).injective.comp
    (complexFibreFormEnergySectionOfSmooth 𝔛 P H).injective

theorem complexFibreSmoothFormToL2_denseRange :
    DenseRange (complexFibreSmoothFormToL2 𝔛 P H) := by
  have hr : Set.range (complexFibreSmoothFormToL2 𝔛 P H) =
      Set.range (complexFibreFormL2Embedding 𝔛 P H) := by
    ext x
    constructor
    · rintro ⟨ω, rfl⟩
      exact ⟨complexFibreFormEnergySectionOfSmooth 𝔛 P H ω, rfl⟩
    · rintro ⟨ω, rfl⟩
      obtain ⟨η, rfl⟩ := (complexFibreFormEnergySectionOfSmooth 𝔛 P H).surjective ω
      exact ⟨η, rfl⟩
  change Dense (Set.range (complexFibreSmoothFormToL2 𝔛 P H))
  rw [hr]
  exact complexFibreLineOneL2ToHilbert_denseRange 𝔛 P H

theorem complexFibreSmoothFormToL2_inner
    (ω η : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    ⟪complexFibreSmoothFormToL2 𝔛 P H ω,
      complexFibreSmoothFormToL2 𝔛 P H η⟫_ℂ =
      complexFibreIntegratedFormPairing 𝔛 P H ω η := by
  rw [complexFibreIntegratedFormPairing_eq_lineOne]
  exact complexFibreLineOneL2ToHilbert_inner 𝔛 P H _ _

theorem complexFibreSmoothFormToL2_norm_sq
    (ω : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    ‖complexFibreSmoothFormToL2 𝔛 P H ω‖ ^ 2 =
      complexFibreIntegratedFormEnergy 𝔛 P H ω := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), complexFibreSmoothFormToL2_inner,
    complexFibreIntegratedFormPairing_self]
  rfl

def complexFibreFormL2CompleteSpace : CompleteSpace (ComplexFibreFormL2 𝔛 P H) :=
  inferInstance

def complexFibreFormL2InnerProductSpace :
    InnerProductSpace ℂ (ComplexFibreFormL2 𝔛 P H) := inferInstance

/-- The energy identity uses the exact original dbar coefficients at every chart. -/
theorem complexFibreIntegratedFormEnergy_dbar
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreIntegratedFormEnergy 𝔛 P H
      (complexFibreOpenLineDbar 𝔛 ⊤ f) =
      complexFibreIntegratedDbarEnergy 𝔛 P H f := rfl

/-- The original global dbar has precisely the accepted integrated dbar energy
as its squared norm in the all-one-form Hilbert completion. -/
theorem complexFibreSmoothFormToL2_dbar_norm_sq
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    ‖complexFibreSmoothFormToL2 𝔛 P H
      (complexFibreOpenLineDbar 𝔛 ⊤ f)‖ ^ 2 =
      complexFibreIntegratedDbarEnergy 𝔛 P H f := by
  rw [complexFibreSmoothFormToL2_norm_sq, complexFibreIntegratedFormEnergy_dbar]

/-- The comparison also preserves the previously checked original global dbar. -/
theorem complexFibreFormEnergySectionOfSmooth_dbar
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreFormEnergySectionOfSmooth 𝔛 P H
      (complexFibreOpenLineDbar 𝔛 ⊤ f) =
      complexFibreLineOneL2OfSmooth 𝔛 P H
        (complexFibreGlobalLineDbar 𝔛
          (complexFibreOpenLineZeroTopEquiv 𝔛 f)) := by
  change complexFibreOpenLineOneTopEquiv 𝔛
      (complexFibreOpenLineDbar 𝔛 ⊤ f) =
    complexFibreGlobalLineDbar 𝔛
      (complexFibreOpenLineZeroTopEquiv 𝔛 f)
  exact congrArg (fun T => T f) (complexFibreOpenLineDbar_top 𝔛)

variable (A : ComplexFibreSmoothAreaDensity 𝔛)

/-- The uncompleted original differential, with the exact smooth domain used by
`ComplexFibreLineL2` and its image in the degree-one Hilbert completion. -/
def complexFibreLineL2SmoothDbar :
    ComplexFibreLineEnergySection 𝔛 P A H →ₗ[ℂ]
      ComplexFibreFormL2 𝔛 P H :=
  (complexFibreSmoothFormToL2 𝔛 P H).comp
    ((complexFibreOpenLineDbar 𝔛 ⊤).comp
      (complexFibreLineEnergySectionEquiv 𝔛 P A H).toLinearMap)

theorem complexFibreLineL2SmoothDbar_norm_sq
    (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    ‖complexFibreLineL2SmoothDbar 𝔛 P H A f‖ ^ 2 =
      complexFibreIntegratedDbarEnergy 𝔛 P H
        (complexFibreLineEnergySectionEquiv 𝔛 P A H f) :=
  complexFibreSmoothFormToL2_dbar_norm_sq 𝔛 P H _

end ArithCoh.Archimedean.AtlasPort