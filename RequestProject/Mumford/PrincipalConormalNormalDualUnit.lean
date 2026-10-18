module
public import RequestProject.Mumford.PrincipalConormalUnit

/-!
# The original Cartier normal dual under a unit equation change

On I/I², [uf] is the image of the ORIGINAL generator under the residue
unit. The inverse residue unit on Hom_D(I/I²,D) cancels this change,
uniquely and with its strict two-unit cocycle. No synthetic line map.
Lean source candidate awaiting kernel compilation.
-/
@[expose] public section
noncomputable section

namespace ArithCoh.Mumford.PrincipalConormalNormalDualUnit
open PrincipalConormalFrame PrincipalConormalUnit

variable {A : Type*} [CommRing A]

/-- A genuine invertible residue class in the ORIGINAL Cartier quotient. -/
def residueUnit (f : A) (u : Aˣ) : DivisorRing f :=
  Ideal.Quotient.mk (EquationIdeal f) (u : A)

def residueUnitInv (f : A) (u : Aˣ) : DivisorRing f :=
  Ideal.Quotient.mk (EquationIdeal f) ((u⁻¹ : Aˣ) : A)

theorem residueUnit_mul_inv (f : A) (u : Aˣ) :
    residueUnit f u * residueUnitInv f u = 1 := by
  unfold residueUnit residueUnitInv
  rw [← map_mul]
  simp

theorem residueUnit_inv_mul (f : A) (u : Aˣ) :
    residueUnitInv f u * residueUnit f u = 1 := by
  rw [mul_comm]
  exact residueUnit_mul_inv f u

/-- Equality in the actual Cartier conormal over D=A/I, not merely
an equality after restriction of scalars to the ambient ring A. -/
theorem unitEquationClass_quotient (f : A) (u : Aˣ) :
    (EquationIdeal f).toCotangent (unitEquationElement f u) =
      residueUnit f u • equationClass f := by
  exact PrincipalConormalUnit.unitEquationClass_quotient f u

/-- The actual normal functional evaluated on [u f], with no
new normal-line type or chosen target isomorphism. -/
def normalUnitEvaluation (f : A) (u : Aˣ)
    (φ : Module.Dual (DivisorRing f) (EquationIdeal f).Cotangent) : DivisorRing f :=
  φ ((EquationIdeal f).toCotangent (unitEquationElement f u))

/-- Change of the ORIGINAL dual frame, induced by the inverse residue
unit. Its value is in the existing normal dual. -/
def normalReframe (f : A) (u : Aˣ)
    (φ : Module.Dual (DivisorRing f) (EquationIdeal f).Cotangent) :
    Module.Dual (DivisorRing f) (EquationIdeal f).Cotangent :=
  residueUnitInv f u • φ

/-- The ORIGINAL quotient residue unit, retained as a genuine element of
the unit group rather than as a bare coefficient in the quotient. -/
def residueUnitAsUnit (f : A) (u : Aˣ) : (DivisorRing f)ˣ :=
  Units.map (algebraMap A (DivisorRing f)) u

@[simp] theorem residueUnitAsUnit_coe (f : A) (u : Aˣ) :
    (residueUnitAsUnit f u : DivisorRing f) = residueUnit f u := by
  change algebraMap A (DivisorRing f) (u : A) =
    Ideal.Quotient.mk (EquationIdeal f) (u : A)
  rw [Ideal.Quotient.algebraMap_eq]

@[simp] theorem residueUnitAsUnit_inv_coe (f : A) (u : Aˣ) :
    (((residueUnitAsUnit f u)⁻¹ : (DivisorRing f)ˣ) : DivisorRing f) =
      residueUnitInv f u := by
  change algebraMap A (DivisorRing f) ((u⁻¹ : Aˣ) : A) =
    Ideal.Quotient.mk (EquationIdeal f) ((u⁻¹ : Aˣ) : A)
  rw [Ideal.Quotient.algebraMap_eq]

/-- The ORIGINAL normal dual is transported by an actual linear equivalence:
the inverse residue unit acts on every functional. This uses the Mathlib
unit-action equivalence already used by checked PlaneResidueNaturality. -/
def normalReframeEquiv (f : A) (u : Aˣ) :
    Module.Dual (DivisorRing f) (EquationIdeal f).Cotangent ≃ₗ[DivisorRing f]
      Module.Dual (DivisorRing f) (EquationIdeal f).Cotangent :=
  LinearEquiv.smulOfUnit ((residueUnitAsUnit f u)⁻¹)

@[simp] theorem normalReframeEquiv_apply (f : A) (u : Aˣ)
    (φ : Module.Dual (DivisorRing f) (EquationIdeal f).Cotangent) :
    normalReframeEquiv f u φ = normalReframe f u φ := by
  change (((residueUnitAsUnit f u)⁻¹ : (DivisorRing f)ˣ) : DivisorRing f) • φ =
    residueUnitInv f u • φ
  rw [residueUnitAsUnit_inv_coe]

/-- This is a genuine inverse on the entire original normal-dual module,
not merely cancellation after evaluation on a selected equation class. -/
theorem normalReframeEquiv_inverse (f : A) (u : Aˣ)
    (φ : Module.Dual (DivisorRing f) (EquationIdeal f).Cotangent) :
    (normalReframeEquiv f u).symm (normalReframe f u φ) = φ := by
  rw [← normalReframeEquiv_apply]
  exact (normalReframeEquiv f u).symm_apply_apply φ

theorem normalUnitEvaluation_eq (f : A)
    (hf : f ∈ nonZeroDivisors A) (u : Aˣ)
    (φ : Module.Dual (DivisorRing f) (EquationIdeal f).Cotangent) :
    normalUnitEvaluation f u φ = residueUnit f u * normalFrame f hf φ := by
  unfold normalUnitEvaluation
  rw [unitEquationClass_quotient f u, map_smul, normalFrame_apply f hf φ]
  exact smul_eq_mul _ _

theorem normalReframe_coordinate (f : A)
    (hf : f ∈ nonZeroDivisors A) (u : Aˣ)
    (φ : Module.Dual (DivisorRing f) (EquationIdeal f).Cotangent) :
    normalFrame f hf (normalReframe f u φ) =
      residueUnitInv f u * normalFrame f hf φ := by
  unfold normalReframe
  rw [map_smul]
  exact smul_eq_mul _ _

/-- **Unit normalization of the ACTUAL normal dual.** The inverse
unit on the normal functional cancels evaluation on [u f]. -/
theorem normalReframe_cancellation (f : A)
    (hf : f ∈ nonZeroDivisors A) (u : Aˣ)
    (φ : Module.Dual (DivisorRing f) (EquationIdeal f).Cotangent) :
    normalUnitEvaluation f u (normalReframe f u φ) = normalFrame f hf φ := by
  rw [normalUnitEvaluation_eq f hf u (normalReframe f u φ),
      normalReframe_coordinate f hf u φ]
  rw [← mul_assoc, residueUnit_mul_inv, one_mul]

/-- The new equation-frame evaluation uniquely specifies the inverse
normal frame. No abstract comparison is given as a hypothesis. -/
theorem normalReframe_unique (f : A)
    (hf : f ∈ nonZeroDivisors A) (u : Aˣ)
    (φ ψ : Module.Dual (DivisorRing f) (EquationIdeal f).Cotangent)
    (h : normalUnitEvaluation f u ψ = normalFrame f hf φ) :
    ψ = normalReframe f u φ := by
  apply (normalFrame f hf).injective
  rw [normalReframe_coordinate f hf u φ]
  rw [normalUnitEvaluation_eq f hf u ψ] at h
  calc
    normalFrame f hf ψ = (residueUnitInv f u * residueUnit f u) *
        normalFrame f hf ψ := by rw [residueUnit_inv_mul, one_mul]
    _ = residueUnitInv f u * (residueUnit f u * normalFrame f hf ψ) := by ring
    _ = residueUnitInv f u * normalFrame f hf φ := by rw [h]

/-- A second ambient-equation unit changes the dual frame by the
inverse product, giving the actual two-unit cocycle on the dual. -/
theorem normalReframe_cocycle (f : A)
    (hf : f ∈ nonZeroDivisors A) (u v : Aˣ)
    (φ : Module.Dual (DivisorRing f) (EquationIdeal f).Cotangent) :
    normalReframe f (u * v) φ = normalReframe f u (normalReframe f v φ) := by
  apply (normalFrame f hf).injective
  rw [normalReframe_coordinate f hf (u * v) φ,
      normalReframe_coordinate f hf u (normalReframe f v φ),
      normalReframe_coordinate f hf v φ]
  change (Ideal.Quotient.mk (EquationIdeal f) (((u * v)⁻¹ : Aˣ) : A)) *
      normalFrame f hf φ =
      (Ideal.Quotient.mk (EquationIdeal f) ((u⁻¹ : Aˣ) : A)) *
        ((Ideal.Quotient.mk (EquationIdeal f) ((v⁻¹ : Aˣ) : A)) *
          normalFrame f hf φ)
  rw [← mul_assoc, ← map_mul]
  congr 1
  simp [mul_comm]

/-- The two-unit cocycle holds as an equality of ACTUAL linear
equivalences on the entire original normal dual, not only pointwise
after applying one chosen normal-coordinate functional. -/
theorem normalReframeEquiv_cocycle (f : A)
    (hf : f ∈ nonZeroDivisors A) (u v : Aˣ) :
    normalReframeEquiv f (u * v) =
      (normalReframeEquiv f v).trans (normalReframeEquiv f u) := by
  refine LinearEquiv.ext fun φ => ?_
  simpa only [LinearEquiv.trans_apply, normalReframeEquiv_apply] using
    (normalReframe_cocycle f hf u v φ)

end ArithCoh.Mumford.PrincipalConormalNormalDualUnit
