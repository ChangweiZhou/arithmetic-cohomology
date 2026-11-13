import RequestProject.Archimedean.ThetaFamily.OriginalDivisorSmoothGauge
import RequestProject.Archimedean.ThetaFamily.MovingDivisorScalarGaugeDbar

/-!
# The actual original-family gauge receives the scalar Dolbeault identity

A section takes values in the actual original family fibres on an original
physical cover member. Its fixed-parameter frame coefficient is represented
by f. The only regularity assumption is real differentiability of f at the
evaluation point. The potential representative, its differentiability and
its derivative are all constructed in the imported scalar owner.

The displayed function g is proved to represent the actual global gauge
coordinate of this section, using both the actual gauge's local formula
and the scalar representative's proved value. The final equation therefore
concerns that actual gauge coordinate and the original global form α.
This is a fibrewise local operator identity, not a kernel-sheaf comparison.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Set Metric TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
open TwoFrameFibreSectionSheaf

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local instance gaugeReceiverPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "R" => originalDivisorFrameChoice C σ hSmooth p
local notation "F" => originalDivisorPhysicalFamilyFibres C σ hSmooth p (OriginalDivisorFrameChoice.r (originalDivisorFrameChoice C σ hSmooth p))
local notation "D" => originalDivisorRealizationData C σ hSmooth p
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Uin" => movingDivisorInnerOpen C σ hSmooth p (OriginalDivisorFrameChoice.r (originalDivisorFrameChoice C σ hSmooth p)) (OriginalDivisorFrameChoice.positive (originalDivisorFrameChoice C σ hSmooth p)) (OriginalDivisorFrameChoice.target (originalDivisorFrameChoice C σ hSmooth p))
local notation "Uout" => movingDivisorOuterOpen C σ hSmooth p (OriginalDivisorFrameChoice.r (originalDivisorFrameChoice C σ hSmooth p)) (OriginalDivisorFrameChoice.positive (originalDivisorFrameChoice C σ hSmooth p)) (OriginalDivisorFrameChoice.target (originalDivisorFrameChoice C σ hSmooth p))
local notation "κ" => ((2 : ℂ) * Real.pi * Complex.I)

variable (a : ℂ)
  (ha : ‖a‖ < OriginalDivisorFrameChoice.r (originalDivisorFrameChoice C σ hSmooth p) / 4) (b : ComplexRationalPoint C σ)
local notation "j" => complexFibreCanonicalUnitFrameChart C σ b
local notation "ψin" => complexFibreOpenLineFrameChart C σ hSmooth O Uin j
local notation "ψout" => complexFibreOpenLineFrameChart C σ hSmooth O Uout j
local notation "sin" => movingDivisorInnerSection C σ hSmooth p (OriginalDivisorFrameChoice.r (originalDivisorFrameChoice C σ hSmooth p)) (OriginalDivisorFrameChoice.positive (originalDivisorFrameChoice C σ hSmooth p)) (OriginalDivisorFrameChoice.target (originalDivisorFrameChoice C σ hSmooth p)) a ha
local notation "sout" => movingDivisorOuterSection C σ hSmooth p (OriginalDivisorFrameChoice.r (originalDivisorFrameChoice C σ hSmooth p)) (OriginalDivisorFrameChoice.positive (originalDivisorFrameChoice C σ hSmooth p)) (OriginalDivisorFrameChoice.target (originalDivisorFrameChoice C σ hSmooth p)) a ha
local notation "α" => movingDivisorGlobalForm C σ hSmooth p (OriginalDivisorFrameChoice.r (originalDivisorFrameChoice C σ hSmooth p)) (OriginalDivisorFrameChoice.positive (originalDivisorFrameChoice C σ hSmooth p)) (OriginalDivisorFrameChoice.target (originalDivisorFrameChoice C σ hSmooth p)) a ha
local notation "uin" => complexFibreOpenLineZeroRepresentative C σ hSmooth O Uin sin j
local notation "uout" => complexFibreOpenLineZeroRepresentative C σ hSmooth O Uout sout j

/-- The fixed-parameter chart point belongs to the actual inner product cover. -/
def originalDivisorInnerGaugeChartPoint (z : {z : ℂ // z ∈ (ψin).target}) : (D).opens false :=
  ⟨((ψin).symm z.val, ⟨a, ha⟩), ((ψin).map_target z.property).2⟩

/-- The corresponding point uses the full actual physical outer cover. -/
def originalDivisorOuterGaugeChartPoint (z : {z : ℂ // z ∈ (ψout).target}) : (D).opens true :=
  ⟨((ψout).symm z.val, ⟨a, ha⟩), ((ψout).map_target z.property).2⟩

/-- A concrete representative of the gauged inner coefficient. -/
def originalDivisorInnerGaugeCoordinateRepresentative (f : ℂ → ℂ) : ℂ → ℂ :=
  fun w => Complex.exp (κ * uin w) * f w

/-- A concrete representative of the gauged outer coefficient. -/
def originalDivisorOuterGaugeCoordinateRepresentative (f : ℂ → ℂ) : ℂ → ℂ :=
  fun w => Complex.exp (κ * uout w) * f w

/-- The constructed representative equals the actual global gauge coordinate
of the actual family section on the entire receiving inner chart target. -/
theorem originalDivisorInnerGaugeCoordinateRepresentative_value
    (s : ∀ x : (D).opens false, F x.val) (f : ℂ → ℂ)
    (hrep : ∀ w : {w : ℂ // w ∈ (ψin).target},
      f w.val = (D).familyCoord false
        (originalDivisorInnerGaugeChartPoint C σ hSmooth p a ha b w)
        (s (originalDivisorInnerGaugeChartPoint C σ hSmooth p a ha b w)))
    (z : {z : ℂ // z ∈ (ψin).target}) :
    originalDivisorInnerGaugeCoordinateRepresentative C σ hSmooth p a ha b f z.val =
      originalDivisorSmoothGauge C σ hSmooth p
        (originalDivisorInnerGaugeChartPoint C σ hSmooth p a ha b z).val
        (s (originalDivisorInnerGaugeChartPoint C σ hSmooth p a ha b z)) := by
  have hu : uin z.val = originalDivisorGaugePotential C σ hSmooth p false
      (originalDivisorInnerGaugeChartPoint C σ hSmooth p a ha b z) :=
    movingDivisorInnerScalarRepresentative_value C σ hSmooth p
      (R).r (R).positive (R).target a ha b z
  rw [originalDivisorSmoothGauge_local_formula C σ hSmooth p false
    (originalDivisorInnerGaugeChartPoint C σ hSmooth p a ha b z)]
  change Complex.exp (κ * uin z.val) * f z.val = _
  rw [hu, hrep z]

/-- The same representation equality holds throughout every outer chart,
including physical points outside the initially chosen coordinate chart. -/
theorem originalDivisorOuterGaugeCoordinateRepresentative_value
    (s : ∀ x : (D).opens true, F x.val) (f : ℂ → ℂ)
    (hrep : ∀ w : {w : ℂ // w ∈ (ψout).target},
      f w.val = (D).familyCoord true
        (originalDivisorOuterGaugeChartPoint C σ hSmooth p a ha b w)
        (s (originalDivisorOuterGaugeChartPoint C σ hSmooth p a ha b w)))
    (z : {z : ℂ // z ∈ (ψout).target}) :
    originalDivisorOuterGaugeCoordinateRepresentative C σ hSmooth p a ha b f z.val =
      originalDivisorSmoothGauge C σ hSmooth p
        (originalDivisorOuterGaugeChartPoint C σ hSmooth p a ha b z).val
        (s (originalDivisorOuterGaugeChartPoint C σ hSmooth p a ha b z)) := by
  have hu : uout z.val = originalDivisorGaugePotential C σ hSmooth p true
      (originalDivisorOuterGaugeChartPoint C σ hSmooth p a ha b z) :=
    movingDivisorOuterScalarRepresentative_value C σ hSmooth p
      (R).r (R).positive (R).target a ha b z
  rw [originalDivisorSmoothGauge_local_formula C σ hSmooth p true
    (originalDivisorOuterGaugeChartPoint C σ hSmooth p a ha b z)]
  change Complex.exp (κ * uout z.val) * f z.val = _
  rw [hu, hrep z]

/-- The local operator dbar − 2πi α acts on the proved representative of the
actual inner gauge coordinate. Only the section coefficient's representation
and differentiability are supplied; no potential equation is a premise. -/
theorem originalDivisorSmoothGauge_inner_localDbar
    (s : ∀ x : (D).opens false, F x.val) (f : ℂ → ℂ)
    (hrep : ∀ w : {w : ℂ // w ∈ (ψin).target},
      f w.val = (D).familyCoord false
        (originalDivisorInnerGaugeChartPoint C σ hSmooth p a ha b w)
        (s (originalDivisorInnerGaugeChartPoint C σ hSmooth p a ha b w)))
    (z : {z : ℂ // z ∈ (ψin).target}) (hf : DifferentiableAt ℝ f z.val) :
    localDbar (originalDivisorInnerGaugeCoordinateRepresentative C σ hSmooth p a ha b f) z.val -
        κ * ((α).val j ⟨z.val, z.property.1, mem_univ _⟩ 1) *
          (originalDivisorSmoothGauge C σ hSmooth p
            (originalDivisorInnerGaugeChartPoint C σ hSmooth p a ha b z).val
            (s (originalDivisorInnerGaugeChartPoint C σ hSmooth p a ha b z))) =
      originalDivisorGaugeFactor C σ hSmooth p false
        (originalDivisorInnerGaugeChartPoint C σ hSmooth p a ha b z) * localDbar f z.val := by
  have h := movingDivisorInnerUnitScalarGauge_localDbar C σ hSmooth p
    (R).r (R).positive (R).target a ha b f z hf
  change localDbar (originalDivisorInnerGaugeCoordinateRepresentative C σ hSmooth p a ha b f) z.val -
      κ * ((α).val j ⟨z.val, z.property.1, mem_univ _⟩ 1) *
        originalDivisorInnerGaugeCoordinateRepresentative C σ hSmooth p a ha b f z.val =
      Complex.exp (κ * uin z.val) * localDbar f z.val at h
  rw [originalDivisorInnerGaugeCoordinateRepresentative_value C σ hSmooth p a ha b s f hrep z] at h
  have hu : uin z.val = originalDivisorGaugePotential C σ hSmooth p false
      (originalDivisorInnerGaugeChartPoint C σ hSmooth p a ha b z) :=
    movingDivisorInnerScalarRepresentative_value C σ hSmooth p
      (R).r (R).positive (R).target a ha b z
  rw [hu] at h
  exact h

/-- The identical actual operator identity holds on the full physical outer
cover. This consumes the outer section's constructed scalar differential. -/
theorem originalDivisorSmoothGauge_outer_localDbar
    (s : ∀ x : (D).opens true, F x.val) (f : ℂ → ℂ)
    (hrep : ∀ w : {w : ℂ // w ∈ (ψout).target},
      f w.val = (D).familyCoord true
        (originalDivisorOuterGaugeChartPoint C σ hSmooth p a ha b w)
        (s (originalDivisorOuterGaugeChartPoint C σ hSmooth p a ha b w)))
    (z : {z : ℂ // z ∈ (ψout).target}) (hf : DifferentiableAt ℝ f z.val) :
    localDbar (originalDivisorOuterGaugeCoordinateRepresentative C σ hSmooth p a ha b f) z.val -
        κ * ((α).val j ⟨z.val, z.property.1, mem_univ _⟩ 1) *
          (originalDivisorSmoothGauge C σ hSmooth p
            (originalDivisorOuterGaugeChartPoint C σ hSmooth p a ha b z).val
            (s (originalDivisorOuterGaugeChartPoint C σ hSmooth p a ha b z))) =
      originalDivisorGaugeFactor C σ hSmooth p true
        (originalDivisorOuterGaugeChartPoint C σ hSmooth p a ha b z) * localDbar f z.val := by
  have h := movingDivisorOuterUnitScalarGauge_localDbar C σ hSmooth p
    (R).r (R).positive (R).target a ha b f z hf
  change localDbar (originalDivisorOuterGaugeCoordinateRepresentative C σ hSmooth p a ha b f) z.val -
      κ * ((α).val j ⟨z.val, z.property.1, mem_univ _⟩ 1) *
        originalDivisorOuterGaugeCoordinateRepresentative C σ hSmooth p a ha b f z.val =
      Complex.exp (κ * uout z.val) * localDbar f z.val at h
  rw [originalDivisorOuterGaugeCoordinateRepresentative_value C σ hSmooth p a ha b s f hrep z] at h
  have hu : uout z.val = originalDivisorGaugePotential C σ hSmooth p true
      (originalDivisorOuterGaugeChartPoint C σ hSmooth p a ha b z) :=
    movingDivisorOuterScalarRepresentative_value C σ hSmooth p
      (R).r (R).positive (R).target a ha b z
  rw [hu] at h
  exact h

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
