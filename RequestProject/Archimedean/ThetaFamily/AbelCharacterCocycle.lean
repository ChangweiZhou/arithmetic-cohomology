module

public import RequestProject.Archimedean.ThetaFamily.AbelPeriodCocycleLocalConstancy
public import RequestProject.Archimedean.ThetaFamily.OpenLocallyConstantUnitSection
public import RequestProject.Archimedean.ComplexFibreSmoothLineCechPrimitive

/-! Real characters applied to actual integral periods give genuine holomorphic
unit-line Čech cocycles on the actual disk opens. The original frame's canonical
unit coefficient is retained, so no arbitrary frame is identified with the unit. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.SheafCoh

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelCharacterCocycleTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

/-- The actual analytic open associated with the original chart disk. -/
def abelDiskOpen (D : AbelChartDisk C σ hSmooth) : ComplexFibreAnalyticOpen C σ :=
  ⟨D.domain C σ hSmooth, D.isOpen_domain C σ hSmooth⟩

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- A real character evaluated only on genuine period-valued transitions. -/
def abelCharacterTransition (p : ComplexRationalPoint C σ)
    (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (D E : AbelChartDisk C σ hSmooth)
    (q : ↥(abelDiskOpen C σ hSmooth D ⊓ abelDiskOpen C σ hSmooth E)) : ℂ :=
  χ (abelPeriodTransition C σ hSmooth p D E q)

theorem abelCharacterTransition_isLocallyConstant (p : ComplexRationalPoint C σ)
    (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (D E : AbelChartDisk C σ hSmooth) :
    IsLocallyConstant (abelCharacterTransition C σ hSmooth p χ D E) :=
  (abelPeriodTransition_isLocallyConstant C σ hSmooth p D E).comp (fun v => (χ v : ℂ))

/-- The actual open smooth section, with its original unit-frame correction. -/
def abelCharacterCochain (p : ComplexRationalPoint C σ)
    (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (D E : AbelChartDisk C σ hSmooth) :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O
      (abelDiskOpen C σ hSmooth D ⊓ abelDiskOpen C σ hSmooth E) :=
  openLocallyConstantUnitSection C σ hSmooth _
    (abelCharacterTransition C σ hSmooth p χ D E)
    (abelCharacterTransition_isLocallyConstant C σ hSmooth p χ D E)

@[simp] theorem abelCharacterCochain_apply (p : ComplexRationalPoint C σ)
    (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (D E : AbelChartDisk C σ hSmooth)
    (a : ComplexFibreLineFrameChartIndex C σ O)
    (z : ↥(complexFibreOpenLineFrameChart C σ hSmooth O
      (abelDiskOpen C σ hSmooth D ⊓ abelDiskOpen C σ hSmooth E) a).target) :
    (abelCharacterCochain C σ hSmooth p χ D E).val a z =
      complexFibreCanonicalUnitCoefficient C σ hSmooth a z.val *
        (χ (abelPeriodTransition C σ hSmooth p D E
          ⟨(complexFibreLineFrameChart C σ hSmooth O a).symm z.val, z.property.2⟩) : ℂ) := rfl

/-- After division by the genuine nonzero unit coefficient, the value is real. -/
theorem abelCharacterCochain_scalar_im_zero (p : ComplexRationalPoint C σ)
    (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (D E : AbelChartDisk C σ hSmooth)
    (a : ComplexFibreLineFrameChartIndex C σ O)
    (z : ↥(complexFibreOpenLineFrameChart C σ hSmooth O
      (abelDiskOpen C σ hSmooth D ⊓ abelDiskOpen C σ hSmooth E) a).target) :
    ((abelCharacterCochain C σ hSmooth p χ D E).val a z /
      complexFibreCanonicalUnitCoefficient C σ hSmooth a z.val).im = 0 := by
  rw [abelCharacterCochain_apply, mul_div_cancel_left₀ _
    (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth a z.val z.property.1)]
  exact Complex.ofReal_im _

theorem abelCharacterCochain_dbar (p : ComplexRationalPoint C σ)
    (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (D E : AbelChartDisk C σ hSmooth) :
    complexFibreOpenLineDbar C σ hSmooth O _
      (abelCharacterCochain C σ hSmooth p χ D E) = 0 :=
  openLocallyConstantUnitSection_dbar C σ hSmooth _ _ _

/-- The literal restricted sections satisfy the actual Čech cocycle law. -/
theorem abelCharacterCochain_cocycle {ι : Type}
    (p : ComplexRationalPoint C σ)
    (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (D : ι → AbelChartDisk C σ hSmooth) (i j k : ι) :
    complexFibreOpenLineZeroRestrict C σ hSmooth O
      (triple_le₁₂ (X := TopCat.of (ComplexRationalPoint C σ))
        (fun i => abelDiskOpen C σ hSmooth (D i)) i j k)
      (abelCharacterCochain C σ hSmooth p χ (D i) (D j)) +
    complexFibreOpenLineZeroRestrict C σ hSmooth O
      (triple_le₂₃ (X := TopCat.of (ComplexRationalPoint C σ))
        (fun i => abelDiskOpen C σ hSmooth (D i)) i j k)
      (abelCharacterCochain C σ hSmooth p χ (D j) (D k)) =
    complexFibreOpenLineZeroRestrict C σ hSmooth O
      (triple_le₁₃ (X := TopCat.of (ComplexRationalPoint C σ))
        (fun i => abelDiskOpen C σ hSmooth (D i)) i j k)
      (abelCharacterCochain C σ hSmooth p χ (D i) (D k)) := by
  apply Subtype.ext
  funext a z
  change _ * (χ (abelPeriodTransition C σ hSmooth p (D i) (D j)
      ⟨_, z.property.2.1.1, z.property.2.1.2⟩) : ℂ) +
      _ * (χ (abelPeriodTransition C σ hSmooth p (D j) (D k)
        ⟨_, z.property.2.1.2, z.property.2.2⟩) : ℂ) =
      _ * (χ (abelPeriodTransition C σ hSmooth p (D i) (D k)
        ⟨_, z.property.2.1.1, z.property.2.2⟩) : ℂ)
  rw [abelPeriodTransition_cocycle C σ hSmooth p (D i) (D j) (D k) _
    z.property.2.1.1 z.property.2.1.2 z.property.2.2, map_add, Complex.ofReal_add, mul_add]

end ArithCoh.Archimedean.ThetaFamily
