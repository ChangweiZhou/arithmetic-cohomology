module

public import RequestProject.Mumford.PlaneSmoothResidue
public import RequestProject.RelativeCanonical.DeterminantLocalFrame

/-!
# Equation covariance of the actual plane residue

Replacing `F` by `w F`, for a polynomial unit `w`, preserves the ideal and its
actual quotient. In that quotient the Leibniz term `F dw` vanishes: the gradient
and the descended residue functional multiply by `w`, while the inverse residue
generator multiplies by `w⁻¹`. The actual equation class in `I/I²` multiplies by
`w`. These two laws prove equality of the local maps
`det(E) ⊗ (I/I²)^dual → Ω[A/R]` defined from the coordinate determinant frame.

These are affine equation-normalization identities. No global adjunction,
dualizing-sheaf comparison, determinant-of-cohomology statement, or Mumford
isomorphism is asserted.
-/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

open MvPolynomial KaehlerDifferential TensorProduct

namespace ArithCoh.Mumford.PlaneResidueNaturality

open PlaneSmoothResidue

variable (R : Type*) [CommRing R] (F : Ambient R) (w : (Ambient R)ˣ)

def rescaledEquation : Ambient R := (w : Ambient R) * F

def quotientUnit : (PlaneRing R F)ˣ :=
  Units.map (algebraMap (Ambient R) (PlaneRing R F)) w

@[simp] theorem quotientUnit_coe :
    (quotientUnit R F w : PlaneRing R F) = algebraMap (Ambient R) (PlaneRing R F) w := rfl

/-- The identity on the ambient polynomial ring identifies the two actual ideals. -/
theorem rescaledIdeal : Ideal.span {rescaledEquation R F w} = Ideal.span {F} := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨(w⁻¹ : (Ambient R)ˣ), ?_⟩
    change (↑(w⁻¹) : Ambient R) * (↑w * F) = F
    rw [← mul_assoc, w.inv_mul, one_mul]

/-- An actual quotient algebra equivalence, induced by the identity polynomial map. -/
def quotientIdentification :
    PlaneRing R (rescaledEquation R F w) ≃ₐ[R] PlaneRing R F :=
  Ideal.quotientEquivAlgOfEq R (rescaledIdeal R F w)

@[simp] theorem quotientIdentification_mk (p : Ambient R) :
    quotientIdentification R F w (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ p :=
  Ideal.quotientEquivAlgOfEq_mk R (rescaledIdeal R F w) p

def rescaledDf : Forms R F := 1 ⊗ₜ D R (Ambient R) (rescaledEquation R F w)

/-- The extra Leibniz term vanishes in the actual quotient, including for
nonconstant polynomial units. -/
theorem rescaledDf_eq :
    rescaledDf R F w = (quotientUnit R F w : PlaneRing R F) • df R F := by
  rw [rescaledDf, rescaledEquation, Derivation.leibniz, tmul_add, tmul_smul,
    tmul_smul, ← algebraMap_smul (PlaneRing R F) F, algebraMap_equation,
    zero_smul, add_zero, ← algebraMap_smul (PlaneRing R F) (w : Ambient R)]
  rfl

def rescaledPartial (i : Fin 2) : PlaneRing R F :=
  algebraMap (Ambient R) (PlaneRing R F) (pderiv i (rescaledEquation R F w))

@[simp] theorem rescaledPartial_eq (i : Fin 2) :
    rescaledPartial R F w i =
      (quotientUnit R F w : PlaneRing R F) * partialCoordinate R F i := by
  rw [rescaledPartial, rescaledEquation, pderiv_mul, map_add, map_mul, map_mul,
    algebraMap_equation, mul_zero, zero_add]
  simp only [quotientUnit_coe, partialCoordinate, algebraMap_ambient]

/-- This functional uses the actual partial derivatives of the rescaled equation. -/
def rescaledGradient : Forms R F →ₗ[PlaneRing R F] PlaneRing R F where
  toFun e := (PlaneSmoothResidue.formsBasis R F).repr e 0 * rescaledPartial R F w 1 -
    (PlaneSmoothResidue.formsBasis R F).repr e 1 * rescaledPartial R F w 0
  map_add' e e' := by simp only [map_add, Finsupp.add_apply]; ring
  map_smul' a e := by
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem rescaledGradient_apply (e : Forms R F) :
    rescaledGradient R F w e =
      (PlaneSmoothResidue.formsBasis R F).repr e 0 * rescaledPartial R F w 1 -
        (PlaneSmoothResidue.formsBasis R F).repr e 1 * rescaledPartial R F w 0 := rfl

theorem rescaledGradient_eq :
    rescaledGradient R F w = (quotientUnit R F w : PlaneRing R F) • gradientMap R F := by
  apply LinearMap.ext
  intro e
  simp only [rescaledGradient_apply, rescaledPartial_eq, LinearMap.smul_apply,
    gradientMap_apply, smul_eq_mul]
  ring

lemma ker_formsMap_le_rescaledGradient :
    LinearMap.ker (formsMap R F) ≤ LinearMap.ker (rescaledGradient R F w) := by
  intro e he
  have hz : gradientMap R F e = 0 := ker_formsMap_le_gradientMap R F he
  rw [LinearMap.mem_ker, rescaledGradient_eq, LinearMap.smul_apply, hz, smul_zero]

/-- Descent is through the proved actual Kähler quotient kernel. -/
def rescaledResidue : Ω[PlaneRing R F⁄R] →ₗ[PlaneRing R F] PlaneRing R F :=
  (LinearMap.ker (formsMap R F)).liftQ (rescaledGradient R F w)
    (ker_formsMap_le_rescaledGradient R F w) ∘ₗ
      ((formsMap R F).quotKerEquivOfSurjective (formsMap_surjective R F)).symm.toLinearMap

theorem rescaledResidue_formsMap (e : Forms R F) :
    rescaledResidue R F w (formsMap R F e) = rescaledGradient R F w e := by
  have h : ((formsMap R F).quotKerEquivOfSurjective (formsMap_surjective R F)).symm
      (formsMap R F e) = Submodule.Quotient.mk e := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [rescaledResidue, LinearMap.comp_apply, LinearEquiv.coe_coe, h, Submodule.liftQ_apply]

theorem rescaledResidue_eq :
    rescaledResidue R F w = (quotientUnit R F w : PlaneRing R F) • residueMap R F := by
  apply LinearMap.ext
  intro x
  obtain ⟨e, rfl⟩ := formsMap_surjective R F x
  rw [rescaledResidue_formsMap, LinearMap.smul_apply, residueMap_formsMap,
    rescaledGradient_eq, LinearMap.smul_apply]

variable (hunit : IsUnit (partialCoordinate R F 1))

/-- Its linear map is the residue descended from the actual rescaled gradient. -/
def rescaledResidueEquiv : Ω[PlaneRing R F⁄R] ≃ₗ[PlaneRing R F] PlaneRing R F :=
  (residueEquiv hunit).trans
    (LinearEquiv.smulOfUnit (quotientUnit R F w))

theorem rescaledResidueEquiv_apply (x : Ω[PlaneRing R F⁄R]) :
    rescaledResidueEquiv R F w hunit x = rescaledResidue R F w x := by
  rw [rescaledResidue_eq, LinearMap.smul_apply]
  rfl

/-- The specified inverse residue generator has the inverse unit transition. -/
theorem rescaledResidueEquiv_symm_one :
    (rescaledResidueEquiv R F w hunit).symm 1 =
      (↑((quotientUnit R F w)⁻¹) : PlaneRing R F) • (residueEquiv hunit).symm 1 := by
  apply (rescaledResidueEquiv R F w hunit).injective
  rw [LinearEquiv.apply_symm_apply]
  have h : residueMap R F ((residueEquiv hunit).symm 1) = 1 :=
    (residueEquiv hunit).apply_symm_apply 1
  change 1 = (quotientUnit R F w : PlaneRing R F) * residueMap R F
    ((↑((quotientUnit R F w)⁻¹) : PlaneRing R F) • (residueEquiv hunit).symm 1)
  rw [map_smul, h, smul_eq_mul, mul_one, (quotientUnit R F w).mul_inv]

abbrev EquationIdeal := Ideal.span {F}

def equationElement : EquationIdeal R F :=
  ⟨F, Ideal.subset_span (Set.mem_singleton _)⟩

def equationClass : (EquationIdeal R F).Cotangent :=
  (EquationIdeal R F).toCotangent (equationElement R F)

def rescaledEquationElement : EquationIdeal R F :=
  ⟨rescaledEquation R F w,
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))⟩

def rescaledEquationClass : (EquationIdeal R F).Cotangent :=
  (EquationIdeal R F).toCotangent (rescaledEquationElement R F w)

/-- Scaling of the actual defining-equation class in `I/I²`. -/
theorem rescaledEquationClass_eq :
    rescaledEquationClass R F w =
      (quotientUnit R F w : PlaneRing R F) • equationClass R F := by
  rw [quotientUnit_coe, algebraMap_ambient]
  change (EquationIdeal R F).toCotangent ((w : Ambient R) • equationElement R F) =
    (Ideal.Quotient.mk (EquationIdeal R F) (w : Ambient R)) • equationClass R F
  rw [map_smul]
  rfl

/-- The corresponding actual transition on the normal dual has inverse weight. -/
def normalDualTransition :
    Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent ≃ₗ[PlaneRing R F]
      Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent :=
  LinearEquiv.smulOfUnit ((quotientUnit R F w)⁻¹)

theorem normalDualTransition_evaluation
    (φ : Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent) :
    normalDualTransition R F w φ (rescaledEquationClass R F w) = φ (equationClass R F) := by
  change (↑((quotientUnit R F w)⁻¹) : PlaneRing R F) •
    φ (rescaledEquationClass R F w) = _
  rw [rescaledEquationClass_eq, map_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, (quotientUnit R F w).inv_mul, one_mul]

abbrev AmbientDeterminant := ⋀[PlaneRing R F]^2 (Forms R F)

def normalEvaluation (c : (EquationIdeal R F).Cotangent) :
    Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent →ₗ[PlaneRing R F] PlaneRing R F :=
  LinearMap.applyₗ c

/-- A genuine map from the ambient determinant and the actual conormal dual.
The determinant frame is the exterior product of the polynomial coordinate frame. -/
def frameAdjunction (c : (EquationIdeal R F).Cotangent) (η : Ω[PlaneRing R F⁄R]) :
    AmbientDeterminant R F ⊗[PlaneRing R F]
      Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent →ₗ[PlaneRing R F]
        Ω[PlaneRing R F⁄R] :=
  TensorProduct.lift
    ((RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F)).toLinearMap.smulRight
      ((normalEvaluation R F c).smulRight η))

@[simp] theorem frameAdjunction_tmul (c : (EquationIdeal R F).Cotangent)
    (η : Ω[PlaneRing R F⁄R]) (t : AmbientDeterminant R F)
    (φ : Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent) :
    frameAdjunction R F c η (t ⊗ₜ φ) =
      (RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F) t * φ c) • η := by
  simp only [frameAdjunction, TensorProduct.lift.tmul, LinearMap.smulRight_apply,
    LinearMap.smul_apply, LinearEquiv.coe_coe, normalEvaluation, LinearMap.applyₗ_apply_apply,
    smul_smul]

def equationAdjunction :
    AmbientDeterminant R F ⊗[PlaneRing R F]
      Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent →ₗ[PlaneRing R F]
        Ω[PlaneRing R F⁄R] :=
  frameAdjunction R F (equationClass R F) ((residueEquiv hunit).symm 1)

def rescaledEquationAdjunction :
    AmbientDeterminant R F ⊗[PlaneRing R F]
      Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent →ₗ[PlaneRing R F]
        Ω[PlaneRing R F⁄R] :=
  frameAdjunction R F (rescaledEquationClass R F w)
    ((rescaledResidueEquiv R F w hunit).symm 1)

/-- Exact equation-independence of the local determinant-to-differentials map. -/
theorem equationAdjunction_independent :
    rescaledEquationAdjunction R F w hunit = equationAdjunction R F hunit := by
  apply TensorProduct.ext'
  intro t φ
  rw [rescaledEquationAdjunction, equationAdjunction, frameAdjunction_tmul,
    frameAdjunction_tmul, rescaledEquationClass_eq, map_smul,
    rescaledResidueEquiv_symm_one, smul_smul]
  congr 1
  change (_ * ((quotientUnit R F w : PlaneRing R F) * _)) *
    ↑((quotientUnit R F w)⁻¹) = _
  calc
    _ = (RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F) t * φ (equationClass R F)) *
        ((quotientUnit R F w : PlaneRing R F) * ↑((quotientUnit R F w)⁻¹)) := by ring
    _ = _ := by rw [(quotientUnit R F w).mul_inv, mul_one]

end ArithCoh.Mumford.PlaneResidueNaturality
