import RequestProject.Archimedean.ThetaFamily.OriginalDivisorAnalyticRealization
import RequestProject.Archimedean.ThetaFamily.MovingDivisorOpenUnitScalarValues
import RequestProject.Archimedean.ThetaFamily.MovingDivisorOuterJointRegularity

/-!
# The actual original-family smooth scalar gauge

The single frame/radius choice and actual two-frame Data are those of the
original analytic realization. The scalars are evaluations of the genuine
open unit-line sections. Their proved positive jump cancels the proved
positive coordinate transition. Thus the local formulas glue to a
complex-linear coordinate on every actual family fibre, with a constructed
inverse. The independent point-family gauge commutes with the already
constructed realization.

Regularity is stated in literal scalar chart representatives: the chosen
chart covers the whole physical inner open, and every original canonical
unit chart is available on the outer open. Both forward and inverse
multipliers are jointly smooth and holomorphic in the bounded parameter.
These are smooth gauges, with no claim of joint curve holomorphy, no
kernel-sheaf inverse, and no differential equation asserted in this owner.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Set Metric TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
open TwoFrameFibreSectionSheaf ScalarAnalyticFibreSections

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local instance gaugePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "R" => originalDivisorFrameChoice C σ hSmooth p
local notation "B" => originalDivisorPhysicalBase C σ (OriginalDivisorFrameChoice.r (originalDivisorFrameChoice C σ hSmooth p))
local notation "F" => originalDivisorPhysicalFamilyFibres C σ hSmooth p (OriginalDivisorFrameChoice.r (originalDivisorFrameChoice C σ hSmooth p))
local notation "G" => originalDivisorPhysicalPointFibres C σ hSmooth p (OriginalDivisorFrameChoice.r (originalDivisorFrameChoice C σ hSmooth p))
local notation "D" => originalDivisorRealizationData C σ hSmooth p
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "j₀" => complexFibreCanonicalUnitFrameChart C σ p
local notation "κ" => ((2 : ℂ) * Real.pi * Complex.I)
local notation "U₀" => movingDivisorInnerOpen C σ hSmooth p (OriginalDivisorFrameChoice.r (originalDivisorFrameChoice C σ hSmooth p)) (OriginalDivisorFrameChoice.positive (originalDivisorFrameChoice C σ hSmooth p)) (OriginalDivisorFrameChoice.target (originalDivisorFrameChoice C σ hSmooth p))
local notation "U₁" => movingDivisorOuterOpen C σ hSmooth p (OriginalDivisorFrameChoice.r (originalDivisorFrameChoice C σ hSmooth p)) (OriginalDivisorFrameChoice.positive (originalDivisorFrameChoice C σ hSmooth p)) (OriginalDivisorFrameChoice.target (originalDivisorFrameChoice C σ hSmooth p))

/-- Actual unit-frame evaluation of the existing inner/outer potential section. -/
def originalDivisorGaugePotential (i : Bool) (x : (D).opens i) : ℂ := by
  cases i with
  | false =>
      exact complexFibreOpenUnitScalarValue C σ hSmooth U₀
        (movingDivisorInnerSection C σ hSmooth p (R).r (R).positive (R).target
          x.val.2.val x.val.2.property) ⟨x.val.1, x.property⟩
  | true =>
      exact complexFibreOpenUnitScalarValue C σ hSmooth U₁
        (movingDivisorOuterSection C σ hSmooth p (R).r (R).positive (R).target
          x.val.2.val x.val.2.property) ⟨x.val.1, x.property⟩

/-- The original scalar jump on the actual physical product overlap. -/
theorem originalDivisorGaugePotential_coboundary
    (x : ((D).opens false ⊓ (D).opens true : Opens B)) :
    originalDivisorGaugePotential C σ hSmooth p true ⟨x.val, x.property.2⟩ -
      originalDivisorGaugePotential C σ hSmooth p false ⟨x.val, x.property.1⟩ =
      divisorLogCocycle x.val.2.val ((φ j₀) x.val.1) := by
  exact movingDivisorOpenUnitScalarValue_coboundary C σ hSmooth p
    (R).r (R).positive (R).target x.val.2.val x.val.2.property
    ⟨x.val.1, x.property⟩

/-- The actual Data's transition is the exponential of precisely that scalar. -/
theorem originalDivisorGauge_transition
    (x : ((D).opens false ⊓ (D).opens true : Opens B)) :
    (D).transition x = Complex.exp (κ * divisorLogCocycle x.val.2.val ((φ j₀) x.val.1)) := rfl

/-- The positive exponential multiplying each original family coordinate. -/
def originalDivisorGaugeFactor (i : Bool) (x : (D).opens i) : ℂ :=
  Complex.exp (κ * originalDivisorGaugePotential C σ hSmooth p i x)

theorem originalDivisorGaugeFactor_ne_zero (i : Bool) (x : (D).opens i) :
    originalDivisorGaugeFactor C σ hSmooth p i x ≠ 0 :=
  Complex.exp_ne_zero _

/-- The inverse factor is constructed by the negative exponential. -/
theorem originalDivisorGaugeFactor_inverse (i : Bool) (x : (D).opens i) :
    (originalDivisorGaugeFactor C σ hSmooth p i x)⁻¹ =
      Complex.exp (-(κ * originalDivisorGaugePotential C σ hSmooth p i x)) := by
  exact (Complex.exp_neg _).symm

/-- Positive jump and positive coordinate transition give matching gauge factors. -/
theorem originalDivisorGaugeFactor_change
    (x : ((D).opens false ⊓ (D).opens true : Opens B)) :
    originalDivisorGaugeFactor C σ hSmooth p false ⟨x.val, x.property.1⟩ *
      (D).transition x =
      originalDivisorGaugeFactor C σ hSmooth p true ⟨x.val, x.property.2⟩ := by
  have h := originalDivisorGaugePotential_coboundary C σ hSmooth p x
  have hsum :
      originalDivisorGaugePotential C σ hSmooth p false ⟨x.val, x.property.1⟩ +
        divisorLogCocycle x.val.2.val ((φ j₀) x.val.1) =
      originalDivisorGaugePotential C σ hSmooth p true ⟨x.val, x.property.2⟩ := by
    rw [← h]
    ring
  rw [originalDivisorGaugeFactor, originalDivisorGaugeFactor,
    originalDivisorGauge_transition, ← Complex.exp_add, ← mul_add, hsum]

/-- This private scalar algebra is consumed only by the actual local gauges. -/
private def exponentialCoordinate (u : ℂ) : ℂ ≃ₗ[ℂ] ℂ where
  toFun z := Complex.exp u * z
  invFun z := Complex.exp (-u) * z
  left_inv z := by
    change Complex.exp (-u) * (Complex.exp u * z) = z
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  right_inv z := by
    change Complex.exp u * (Complex.exp (-u) * z) = z
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  map_add' z w := mul_add _ _ _
  map_smul' a z := by
    simp only [smul_eq_mul, RingHom.id_apply]
    ring

/-- Each local gauge uses the actual family frame and the actual potential. -/
def originalDivisorLocalGauge (i : Bool) (x : (D).opens i) : F x.val ≃ₗ[ℂ] ℂ :=
  ((D).familyCoord i x).trans
    (exponentialCoordinate (κ * originalDivisorGaugePotential C σ hSmooth p i x))

theorem originalDivisorLocalGauge_apply (i : Bool) (x : (D).opens i) (v : F x.val) :
    originalDivisorLocalGauge C σ hSmooth p i x v =
      originalDivisorGaugeFactor C σ hSmooth p i x * (D).familyCoord i x v := rfl

theorem originalDivisorLocalGauge_symm_apply (i : Bool) (x : (D).opens i) (z : ℂ) :
    (originalDivisorLocalGauge C σ hSmooth p i x).symm z =
      ((D).familyCoord i x).symm
        (Complex.exp (-(κ * originalDivisorGaugePotential C σ hSmooth p i x)) * z) := rfl

/-- The constructed actual local linear equivalences agree on the overlap. -/
theorem originalDivisorLocalGauge_overlap (x : B)
    (h₀ : x ∈ (D).opens false) (h₁ : x ∈ (D).opens true) :
    originalDivisorLocalGauge C σ hSmooth p false ⟨x, h₀⟩ =
      originalDivisorLocalGauge C σ hSmooth p true ⟨x, h₁⟩ := by
  apply LinearEquiv.ext
  intro v
  rw [originalDivisorLocalGauge_apply, originalDivisorLocalGauge_apply,
    (D).family_change ⟨x, h₀, h₁⟩, ← mul_assoc,
    originalDivisorGaugeFactor_change C σ hSmooth p ⟨x, h₀, h₁⟩]

/-- A global complex-linear coordinate on each genuine original family fibre.
The choice is between the existing two physical cover members. -/
def originalDivisorSmoothGauge (x : B) : F x ≃ₗ[ℂ] ℂ := by
  classical
  exact if h : x ∈ (D).opens false then
    originalDivisorLocalGauge C σ hSmooth p false ⟨x, h⟩
  else originalDivisorLocalGauge C σ hSmooth p true ⟨x, ((D).covers x).resolve_left h⟩

/-- Both local descriptions hold, independently of the global branch choice. -/
theorem originalDivisorSmoothGauge_eq_local (i : Bool) (x : (D).opens i) :
    originalDivisorSmoothGauge C σ hSmooth p x.val =
      originalDivisorLocalGauge C σ hSmooth p i x := by
  classical
  cases i with
  | false => simp only [originalDivisorSmoothGauge, dif_pos x.property]
  | true =>
      by_cases h : x.val ∈ (D).opens false
      · rw [originalDivisorSmoothGauge, dif_pos h]
        exact originalDivisorLocalGauge_overlap C σ hSmooth p x.val h x.property
      · simp only [originalDivisorSmoothGauge, dif_neg h]

theorem originalDivisorSmoothGauge_local_formula
    (i : Bool) (x : (D).opens i) (v : F x.val) :
    originalDivisorSmoothGauge C σ hSmooth p x.val v =
      Complex.exp (κ * originalDivisorGaugePotential C σ hSmooth p i x) *
        (D).familyCoord i x v := by
  rw [originalDivisorSmoothGauge_eq_local]
  rfl

theorem originalDivisorSmoothGauge_local_inverse
    (i : Bool) (x : (D).opens i) (z : ℂ) :
    (originalDivisorSmoothGauge C σ hSmooth p x.val).symm z =
      ((D).familyCoord i x).symm
        (Complex.exp (-(κ * originalDivisorGaugePotential C σ hSmooth p i x)) * z) := by
  rw [originalDivisorSmoothGauge_eq_local]
  rfl

/-- The point-family gauge is obtained after the constructed actual realization. -/
def originalPointFamilySmoothGauge (x : B) : G x ≃ₗ[ℂ] ℂ :=
  (fibreEquiv D x).symm.trans (originalDivisorSmoothGauge C σ hSmooth p x)

theorem originalPointFamilySmoothGauge_local_formula
    (i : Bool) (x : (D).opens i) (v : G x.val) :
    originalPointFamilySmoothGauge C σ hSmooth p x.val v =
      Complex.exp (κ * originalDivisorGaugePotential C σ hSmooth p i x) *
        (D).originalCoord i x v := by
  change originalDivisorSmoothGauge C σ hSmooth p x.val ((fibreEquiv D x.val).symm v) = _
  rw [originalDivisorSmoothGauge_local_formula C σ hSmooth p i x,
    familyCoord_fibreEquiv_symm]

theorem originalDivisorSmoothGauge_realization (x : B) (v : F x) :
    originalPointFamilySmoothGauge C σ hSmooth p x (fibreEquiv D x v) =
      originalDivisorSmoothGauge C σ hSmooth p x v := by
  exact congrArg (originalDivisorSmoothGauge C σ hSmooth p x)
    ((fibreEquiv D x).symm_apply_apply v)

/-- The inverse gauge commutes with the same realization, on actual fibres. -/
theorem originalDivisorSmoothGauge_realization_inverse (x : B) (z : ℂ) :
    fibreEquiv D x ((originalDivisorSmoothGauge C σ hSmooth p x).symm z) =
      (originalPointFamilySmoothGauge C σ hSmooth p x).symm z := rfl

/-- Pointwise restriction uses precisely the same gauge, with no new choice. -/
theorem originalDivisorSmoothGauge_restrict (V W : Opens B) (h : W ≤ V)
    (s : ∀ x : V, F x.val) (x : W) :
    originalDivisorSmoothGauge C σ hSmooth p x.val (s ⟨x.val, h x.property⟩) =
      (fun y : V => originalDivisorSmoothGauge C σ hSmooth p y.val (s y))
        ⟨x.val, h x.property⟩ := rfl

/-- On the bounded parameter slice the target is literally the independent
original O(q-p) fibre. No transported replacement fibre is introduced. -/
def originalPointDivisorParameterGauge (a : ℂ) (ha : ‖a‖ < (R).r / 4)
    (x : ComplexRationalPoint C σ) :
    GeometricComplexPointFibre
      (originalPointDivisorLine C σ p (originalChartPoint C σ hSmooth p a)) x.val ≃ₗ[ℂ] ℂ :=
  originalPointFamilySmoothGauge C σ hSmooth p (originalCurveSlice C σ (R).r a ha x)

/-- Literal compatibility of the gauge and actual realization on each parameter slice. -/
theorem originalDivisorSmoothGauge_parameter_square
    (a : ℂ) (ha : ‖a‖ < (R).r / 4) (x : ComplexRationalPoint C σ)
    (v : F (originalCurveSlice C σ (R).r a ha x)) :
    originalPointDivisorParameterGauge C σ hSmooth p a ha x
        (fibreEquiv D (originalCurveSlice C σ (R).r a ha x) v) =
      originalDivisorSmoothGauge C σ hSmooth p (originalCurveSlice C σ (R).r a ha x) v :=
  originalDivisorSmoothGauge_realization C σ hSmooth p _ v

/-- On the entire actual inner open the scalar is the literal original inner potential. -/
theorem originalDivisorGaugePotential_inner (x : (D).opens false) :
    originalDivisorGaugePotential C σ hSmooth p false x =
      movingDivisorInnerPotential (R).r (R).positive x.val.2.val ((φ j₀) x.val.1) := by
  have hx : x.val.1 ∈ U₀ := x.property
  change complexFibreOpenUnitScalarValue C σ hSmooth U₀
    (movingDivisorInnerSection C σ hSmooth p (R).r (R).positive (R).target
      x.val.2.val x.val.2.property) ⟨x.val.1, hx⟩ = _
  rw [complexFibreOpenUnitScalarValue_unitFrame C σ hSmooth U₀
    (movingDivisorInnerSection C σ hSmooth p (R).r (R).positive (R).target
      x.val.2.val x.val.2.property) p ⟨x.val.1, hx⟩ hx.1,
    movingDivisorInnerSection_apply_self] <;> rfl

/-- In every original canonical-unit chart the actual outer scalar is exactly
the already constructed jointly regular outer coefficient. -/
theorem originalDivisorGaugePotential_outer_in_chart
    (b : ComplexRationalPoint C σ) (x : (D).opens true)
    (hx : x.val.1 ∈ (φ (complexFibreCanonicalUnitFrameChart C σ b)).source) :
    originalDivisorGaugePotential C σ hSmooth p true x =
      movingDivisorOuterUnitCoefficient C σ hSmooth p (R).r (R).positive (R).target b
        (x.val.2.val, (φ (complexFibreCanonicalUnitFrameChart C σ b)) x.val.1) := by
  let j := complexFibreCanonicalUnitFrameChart C σ b
  let ψ := complexFibreOpenLineFrameChart C σ hSmooth O U₁ j
  have houter : x.val.1 ∈ U₁ := x.property
  have hz : (ψ x.val.1) ∈ ψ.target := ψ.map_source ⟨hx, houter⟩
  change complexFibreOpenUnitScalarValue C σ hSmooth U₁
    (movingDivisorOuterSection C σ hSmooth p (R).r (R).positive (R).target
      x.val.2.val x.val.2.property) ⟨x.val.1, houter⟩ = _
  rw [complexFibreOpenUnitScalarValue_unitFrame C σ hSmooth U₁
    (movingDivisorOuterSection C σ hSmooth p (R).r (R).positive (R).target
      x.val.2.val x.val.2.property) b ⟨x.val.1, houter⟩ hx]
  exact (movingDivisorOuterUnitCoefficient_slice C σ hSmooth p
    (R).r (R).positive (R).target b x.val.2.val x.val.2.property ⟨ψ x.val.1, hz⟩).symm

/-- This formula identifies the global gauge with the smooth inner multiplier
on the whole original physical inner open. -/
theorem originalDivisorSmoothGauge_inner_formula (x : (D).opens false) (v : F x.val) :
    originalDivisorSmoothGauge C σ hSmooth p x.val v =
      Complex.exp (κ * movingDivisorInnerPotential (R).r (R).positive
        x.val.2.val ((φ j₀) x.val.1)) * (D).familyCoord false x v := by
  rw [originalDivisorSmoothGauge_local_formula C σ hSmooth p false x,
    originalDivisorGaugePotential_inner]

/-- The outer chart formulas concern the exact global gauge, including physical
points outside the chosen chart. -/
theorem originalDivisorSmoothGauge_outer_formula
    (b : ComplexRationalPoint C σ) (x : (D).opens true)
    (hx : x.val.1 ∈ (φ (complexFibreCanonicalUnitFrameChart C σ b)).source)
    (v : F x.val) :
    originalDivisorSmoothGauge C σ hSmooth p x.val v =
      Complex.exp (κ * movingDivisorOuterUnitCoefficient C σ hSmooth p
        (R).r (R).positive (R).target b
        (x.val.2.val, (φ (complexFibreCanonicalUnitFrameChart C σ b)) x.val.1)) *
        (D).familyCoord true x v := by
  rw [originalDivisorSmoothGauge_local_formula C σ hSmooth p true x,
    originalDivisorGaugePotential_outer_in_chart C σ hSmooth p b x hx]

/-- Forward and inverse multipliers of the actual inner gauge are jointly smooth.
The first variable is the parameter and the second the original curve coordinate. -/
theorem originalDivisorSmoothGauge_inner_multipliers_contDiffOn :
    ContDiffOn ℝ ∞
      (fun w : ℂ × ℂ => Complex.exp (κ * movingDivisorInnerPotential (R).r (R).positive w.1 w.2))
      (ball (0 : ℂ) ((R).r / 4) ×ˢ ball (0 : ℂ) (R).r) ∧
    ContDiffOn ℝ ∞
      (fun w : ℂ × ℂ => Complex.exp (-(κ * movingDivisorInnerPotential (R).r (R).positive w.1 w.2)))
      (ball (0 : ℂ) ((R).r / 4) ×ˢ ball (0 : ℂ) (R).r) := by
  have h := (contDiffOn_const (c := κ)).mul
    (movingDivisorInnerPotential_contDiffOn_joint C σ hSmooth p (R).r (R).positive (R).target)
  exact ⟨h.cexp, h.neg.cexp⟩

/-- Both inner multipliers are holomorphic in the same bounded parameter. -/
theorem originalDivisorSmoothGauge_inner_multipliers_analyticOnNhd_parameter
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) (R).r) :
    AnalyticOnNhd ℂ
      (fun a => Complex.exp (κ * movingDivisorInnerPotential (R).r (R).positive a z))
      (ball (0 : ℂ) ((R).r / 4)) ∧
    AnalyticOnNhd ℂ
      (fun a => Complex.exp (-(κ * movingDivisorInnerPotential (R).r (R).positive a z)))
      (ball (0 : ℂ) ((R).r / 4)) := by
  have h := (analyticOnNhd_const (v := κ)).mul
    (movingDivisorInnerPotential_analyticOnNhd_parameter C σ hSmooth p
      (R).r (R).positive (R).target hz)
  exact ⟨h.cexp, h.neg.cexp⟩

/-- Forward and inverse multipliers of the actual outer gauge are jointly smooth
in every original chart of the fixed physical outer open. -/
theorem originalDivisorSmoothGauge_outer_multipliers_contDiffOn
    (b : ComplexRationalPoint C σ) :
    ContDiffOn ℝ ∞
      (fun w : ℂ × ℂ => Complex.exp (κ * movingDivisorOuterUnitCoefficient C σ hSmooth p
        (R).r (R).positive (R).target b w))
      (ball (0 : ℂ) ((R).r / 4) ×ˢ
        (complexFibreOpenLineFrameChart C σ hSmooth O U₁
          (complexFibreCanonicalUnitFrameChart C σ b)).target) ∧
    ContDiffOn ℝ ∞
      (fun w : ℂ × ℂ => Complex.exp (-(κ * movingDivisorOuterUnitCoefficient C σ hSmooth p
        (R).r (R).positive (R).target b w)))
      (ball (0 : ℂ) ((R).r / 4) ×ˢ
        (complexFibreOpenLineFrameChart C σ hSmooth O U₁
          (complexFibreCanonicalUnitFrameChart C σ b)).target) := by
  have h := (contDiffOn_const (c := κ)).mul
    (movingDivisorOuterUnitCoefficient_contDiffOn_joint C σ hSmooth p
      (R).r (R).positive (R).target b)
  exact ⟨h.cexp, h.neg.cexp⟩

/-- Both exact outer gauge multipliers are holomorphic in the parameter. -/
theorem originalDivisorSmoothGauge_outer_multipliers_analyticOnNhd_parameter
    (b : ComplexRationalPoint C σ) (z : ℂ)
    (hz : z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O U₁
      (complexFibreCanonicalUnitFrameChart C σ b)).target) :
    AnalyticOnNhd ℂ
      (fun a => Complex.exp (κ * movingDivisorOuterUnitCoefficient C σ hSmooth p
        (R).r (R).positive (R).target b (a, z)))
      (ball (0 : ℂ) ((R).r / 4)) ∧
    AnalyticOnNhd ℂ
      (fun a => Complex.exp (-(κ * movingDivisorOuterUnitCoefficient C σ hSmooth p
        (R).r (R).positive (R).target b (a, z))))
      (ball (0 : ℂ) ((R).r / 4)) := by
  have h := (analyticOnNhd_const (v := κ)).mul
    (movingDivisorOuterUnitCoefficient_analyticOnNhd_parameter C σ hSmooth p
      (R).r (R).positive (R).target b z hz)
  exact ⟨h.cexp, h.neg.cexp⟩

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
