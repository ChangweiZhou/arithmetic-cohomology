module

public import RequestProject.Archimedean.ComplexFibreLineOneL2Hilbert
public import RequestProject.Archimedean.ComplexFibreLineL2Completion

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

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedFormCompletionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The original coefficient of any actual smooth (0,1)-form, extended by zero
outside its chart target. -/
def complexFibreOriginalFormCoefficient
    (ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target then
    ω.val i ⟨z, hz, mem_univ _⟩ 1 else 0

/-- The actual top-open comparison preserves every original form value. -/
theorem complexFibreOpenLineOneTopEquiv_coefficient
    (ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) (v : ℂ) :
    (complexFibreOpenLineOneTopEquiv C σ hSmooth L ω).val i ⟨z, hz⟩ v =
      ω.val i ⟨z, hz, mem_univ _⟩ v := rfl

/-- On dbar the all-form coefficient is the already accepted original dbar
coefficient, including its zero extension. -/
theorem complexFibreOriginalFormCoefficient_dbar
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    complexFibreOriginalFormCoefficient C σ hSmooth L
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ f) i z =
      complexFibreOriginalLineDbarCoefficient C σ hSmooth L f i z := rfl

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- Literal supported Hermitian density for arbitrary actual smooth one-forms. -/
def complexFibreSupportedFormPairingDensity
    (ω η : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i : P.frames) (z : ℂ) : ℂ :=
  (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) *
    ((H.weight i.val z : ℂ) *
      conj (complexFibreOriginalFormCoefficient C σ hSmooth L ω i.val z) *
      complexFibreOriginalFormCoefficient C σ hSmooth L η i.val z)

/-- The new density is the checked all-one-form density on exactly the same
coefficients, partition and metric. -/
theorem complexFibreSupportedFormPairingDensity_eq_lineOne
    (ω η : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i : P.frames) (z : ℂ) :
    complexFibreSupportedFormPairingDensity C σ hSmooth L P H ω η i z =
      complexFibreLineOneL2Density C σ hSmooth L P H
        (complexFibreOpenLineOneTopEquiv C σ hSmooth L ω)
        (complexFibreOpenLineOneTopEquiv C σ hSmooth L η) i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
  · rw [complexFibreLineOneL2Density_apply C σ hSmooth L P H _ _ i z hz]
    simp only [complexFibreSupportedFormPairingDensity,
      complexFibrePartitionChartWeight_apply C σ hSmooth L P i hz,
      complexFibreOriginalFormCoefficient, dif_pos hz, complexFibreLineMetricPairing,
      complexFibreOpenLineOneTopEquiv_coefficient]
  · rw [complexFibreLineOneL2Density_zero_outside C σ hSmooth L P H _ _ i z hz]
    simp only [complexFibreSupportedFormPairingDensity, complexFibrePartitionChartWeight,
      if_neg hz, Complex.ofReal_zero, zero_mul]

theorem complexFibreSupportedFormPairingDensity_integrable
    (ω η : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) (i : P.frames) :
    Integrable (complexFibreSupportedFormPairingDensity C σ hSmooth L P H ω η i) := by
  have hd : complexFibreSupportedFormPairingDensity C σ hSmooth L P H ω η i =
      complexFibreLineOneL2Density C σ hSmooth L P H
        (complexFibreOpenLineOneTopEquiv C σ hSmooth L ω)
        (complexFibreOpenLineOneTopEquiv C σ hSmooth L η) i :=
    funext (complexFibreSupportedFormPairingDensity_eq_lineOne C σ hSmooth L P H ω η i)
  rw [hd]
  exact complexFibreLineOneL2Density_integrable C σ hSmooth L P H _ _ i

/-- The actual integrated pairing on all smooth top-open (0,1)-forms. -/
def complexFibreIntegratedFormPairing
    (ω η : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) : ℂ :=
  ∑ i : P.frames, ∫ z, complexFibreSupportedFormPairingDensity C σ hSmooth L P H ω η i z

theorem complexFibreIntegratedFormPairing_eq_lineOne
    (ω η : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedFormPairing C σ hSmooth L P H ω η =
      complexFibreLineOneL2Pairing C σ hSmooth L P H
        (complexFibreOpenLineOneTopEquiv C σ hSmooth L ω)
        (complexFibreOpenLineOneTopEquiv C σ hSmooth L η) := by
  simp only [complexFibreIntegratedFormPairing, complexFibreLineOneL2Pairing,
    complexFibreSupportedFormPairingDensity_eq_lineOne]

/-- The actual degree-one energy contains the partition and metric, with no
area-density factor. -/
def complexFibreIntegratedFormEnergy
    (ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) : ℝ :=
  ∑ i : P.frames, ∫ z,
    complexFibrePartitionChartWeight C σ hSmooth L P i z *
      (H.weight i.val z * Complex.normSq
        (complexFibreOriginalFormCoefficient C σ hSmooth L ω i.val z))

theorem complexFibreIntegratedFormPairing_self
    (ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedFormPairing C σ hSmooth L P H ω ω =
      (complexFibreIntegratedFormEnergy C σ hSmooth L P H ω : ℂ) := by
  unfold complexFibreIntegratedFormPairing complexFibreIntegratedFormEnergy
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd : complexFibreSupportedFormPairingDensity C σ hSmooth L P H ω ω i =
      fun z => ((complexFibrePartitionChartWeight C σ hSmooth L P i z *
        (H.weight i.val z * Complex.normSq
          (complexFibreOriginalFormCoefficient C σ hSmooth L ω i.val z)) : ℝ) : ℂ) := by
    funext z
    simp only [complexFibreSupportedFormPairingDensity, Complex.ofReal_mul,
      Complex.normSq_eq_conj_mul_self, mul_assoc]
  rw [hd]
  exact integral_complex_ofReal

theorem complexFibreIntegratedFormPairing_pos
    (ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) (hω : ω ≠ 0) :
    0 < (complexFibreIntegratedFormPairing C σ hSmooth L P H ω ω).re := by
  rw [complexFibreIntegratedFormPairing_eq_lineOne]
  apply complexFibreLineOneL2Pairing_pos
  exact fun hz => hω ((complexFibreOpenLineOneTopEquiv C σ hSmooth L).injective
    (hz.trans (map_zero (complexFibreOpenLineOneTopEquiv C σ hSmooth L)).symm))

/-- The checked pre-Hilbert space, now accessed from all current top-open forms. -/
abbrev ComplexFibreFormEnergySection :=
  ComplexFibreLineOneL2PreHilbert C σ hSmooth L P H

/-- No form is lost or added in the comparison with the pre-Hilbert model. -/
def complexFibreFormEnergySectionOfSmooth :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ ≃ₗ[ℂ]
      ComplexFibreFormEnergySection C σ hSmooth L P H :=
  (complexFibreOpenLineOneTopEquiv C σ hSmooth L).trans
    (complexFibreLineOneL2OfSmooth C σ hSmooth L P H)

/-- The all-form degree-one completion reuses the checked Hilbert space. -/
abbrev ComplexFibreFormL2 := ComplexFibreLineOneL2Hilbert C σ hSmooth L P H

def complexFibreFormL2Embedding :
    ComplexFibreFormEnergySection C σ hSmooth L P H →ₗᵢ[ℂ]
      ComplexFibreFormL2 C σ hSmooth L P H :=
  complexFibreLineOneL2ToHilbert C σ hSmooth L P H

/-- The canonical dense linear embedding of every current smooth (0,1)-form. -/
def complexFibreSmoothFormToL2 :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ →ₗ[ℂ]
      ComplexFibreFormL2 C σ hSmooth L P H :=
  (complexFibreFormL2Embedding C σ hSmooth L P H).toLinearMap.comp
    (complexFibreFormEnergySectionOfSmooth C σ hSmooth L P H).toLinearMap

theorem complexFibreSmoothFormToL2_injective :
    Function.Injective (complexFibreSmoothFormToL2 C σ hSmooth L P H) :=
  (complexFibreFormL2Embedding C σ hSmooth L P H).injective.comp
    (complexFibreFormEnergySectionOfSmooth C σ hSmooth L P H).injective

theorem complexFibreSmoothFormToL2_denseRange :
    DenseRange (complexFibreSmoothFormToL2 C σ hSmooth L P H) := by
  have hr : Set.range (complexFibreSmoothFormToL2 C σ hSmooth L P H) =
      Set.range (complexFibreFormL2Embedding C σ hSmooth L P H) := by
    ext x
    constructor
    · rintro ⟨ω, rfl⟩
      exact ⟨complexFibreFormEnergySectionOfSmooth C σ hSmooth L P H ω, rfl⟩
    · rintro ⟨ω, rfl⟩
      obtain ⟨η, rfl⟩ := (complexFibreFormEnergySectionOfSmooth C σ hSmooth L P H).surjective ω
      exact ⟨η, rfl⟩
  change Dense (Set.range (complexFibreSmoothFormToL2 C σ hSmooth L P H))
  rw [hr]
  exact complexFibreLineOneL2ToHilbert_denseRange C σ hSmooth L P H

theorem complexFibreSmoothFormToL2_inner
    (ω η : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    ⟪complexFibreSmoothFormToL2 C σ hSmooth L P H ω,
      complexFibreSmoothFormToL2 C σ hSmooth L P H η⟫_ℂ =
      complexFibreIntegratedFormPairing C σ hSmooth L P H ω η := by
  rw [complexFibreIntegratedFormPairing_eq_lineOne]
  exact complexFibreLineOneL2ToHilbert_inner C σ hSmooth L P H _ _

theorem complexFibreSmoothFormToL2_norm_sq
    (ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    ‖complexFibreSmoothFormToL2 C σ hSmooth L P H ω‖ ^ 2 =
      complexFibreIntegratedFormEnergy C σ hSmooth L P H ω := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), complexFibreSmoothFormToL2_inner,
    complexFibreIntegratedFormPairing_self]
  rfl

def complexFibreFormL2CompleteSpace : CompleteSpace (ComplexFibreFormL2 C σ hSmooth L P H) :=
  inferInstance

def complexFibreFormL2InnerProductSpace :
    InnerProductSpace ℂ (ComplexFibreFormL2 C σ hSmooth L P H) := inferInstance

/-- The energy identity uses the exact original dbar coefficients at every chart. -/
theorem complexFibreIntegratedFormEnergy_dbar
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedFormEnergy C σ hSmooth L P H
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ f) =
      complexFibreIntegratedDbarEnergy C σ hSmooth L P H f := rfl

/-- The original global dbar has precisely the accepted integrated dbar energy
as its squared norm in the all-one-form Hilbert completion. -/
theorem complexFibreSmoothFormToL2_dbar_norm_sq
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    ‖complexFibreSmoothFormToL2 C σ hSmooth L P H
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ f)‖ ^ 2 =
      complexFibreIntegratedDbarEnergy C σ hSmooth L P H f := by
  rw [complexFibreSmoothFormToL2_norm_sq, complexFibreIntegratedFormEnergy_dbar]

/-- The comparison also preserves the previously checked original global dbar. -/
theorem complexFibreFormEnergySectionOfSmooth_dbar
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreFormEnergySectionOfSmooth C σ hSmooth L P H
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ f) =
      complexFibreLineOneL2OfSmooth C σ hSmooth L P H
        (complexFibreGlobalLineDbar C σ hSmooth L
          (complexFibreOpenLineZeroTopEquiv C σ hSmooth L f)) := by
  change complexFibreOpenLineOneTopEquiv C σ hSmooth L
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ f) =
    complexFibreGlobalLineDbar C σ hSmooth L
      (complexFibreOpenLineZeroTopEquiv C σ hSmooth L f)
  exact congrArg (fun T => T f) (complexFibreOpenLineDbar_top C σ hSmooth L)

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)

/-- The uncompleted original differential, with the exact smooth domain used by
`ComplexFibreLineL2` and its image in the degree-one Hilbert completion. -/
def complexFibreLineL2SmoothDbar :
    ComplexFibreLineEnergySection C σ hSmooth L P A H →ₗ[ℂ]
      ComplexFibreFormL2 C σ hSmooth L P H :=
  (complexFibreSmoothFormToL2 C σ hSmooth L P H).comp
    ((complexFibreOpenLineDbar C σ hSmooth L ⊤).comp
      (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).toLinearMap)

theorem complexFibreLineL2SmoothDbar_norm_sq
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    ‖complexFibreLineL2SmoothDbar C σ hSmooth L P H A f‖ ^ 2 =
      complexFibreIntegratedDbarEnergy C σ hSmooth L P H
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f) :=
  complexFibreSmoothFormToL2_dbar_norm_sq C σ hSmooth L P H _

end ArithCoh.Archimedean
