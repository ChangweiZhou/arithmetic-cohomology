module

public import RequestProject.FiniteHermitian.DeterminantLine
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
Uncompiled preparation: canonical exterior-line contraction and five-term insertion.

The forward evaluation map is `contractLeft`, not a selected line isomorphism.
A finite basis is used only to prove its bijectivity on a top exterior line.
The five-term map is constructed from three actual row-determinant maps.
All permutations use the ordinary tensor symmetry. No graded/Koszul sign or
comparison with an arithmetic determinant convention is asserted here.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
open ArithCoh.FiniteHermitian

namespace ArithCoh.Archimedean.ComplexPointInsertion

/-- The actual top exterior power of a complex vector space. -/
abbrev TopExterior (M : Type*) [AddCommGroup M] [Module ℂ M] :=
  ⋀[ℂ]^(Module.finrank ℂ M) M

/-- Finiteness of this line follows from its actual coordinate equivalence. -/
local instance topExteriorFinite (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : FiniteDimensional ℂ (TopExterior V) :=
  FiniteDimensional.of_injective
    (detCoordinate (Module.finBasis ℂ V)).toLinearMap
    (detCoordinate (Module.finBasis ℂ V)).injective

/-- The ordinary exterior/dual determinant line of two cohomology spaces. -/
abbrev CohomologyLine (A0 A1 : Type*)
    [AddCommGroup A0] [Module ℂ A0] [AddCommGroup A1] [Module ℂ A1] :=
  TopExterior A0 ⊗[ℂ] Module.Dual ℂ (TopExterior A1)

section Evaluation
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A basis proves bijectivity; the map being proved bijective is canonical evaluation. -/
theorem topExterior_contractLeft_bijective :
    Function.Bijective (contractLeft ℂ (TopExterior V)) := by
  let b := Module.finBasis ℂ V
  let e : (Module.Dual ℂ (TopExterior V) ⊗[ℂ] TopExterior V) ≃ₗ[ℂ] ℂ :=
    (TensorProduct.comm ℂ (Module.Dual ℂ (TopExterior V)) (TopExterior V)).trans
      (detLineCoordinate b b)
  have he : e.toLinearMap = contractLeft ℂ (TopExterior V) := by
    apply TensorProduct.ext'
    intro φ x
    change detCoordinate b x * φ (detVector b) = φ x
    calc
      detCoordinate b x * φ (detVector b) =
          φ (detCoordinate b x • detVector b) := by
        rw [map_smul]
        rfl
      _ = φ x := congrArg φ (detVector_reconstruct b x)
  rw [← he]
  exact e.bijective

/-- Canonical evaluation on a top exterior line, bundled as an equivalence. -/
def topExteriorEvaluationEquiv :
    (Module.Dual ℂ (TopExterior V) ⊗[ℂ] TopExterior V) ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective (contractLeft ℂ (TopExterior V))
    (topExterior_contractLeft_bijective V)

@[simp] theorem topExteriorEvaluationEquiv_toLinearMap :
    (topExteriorEvaluationEquiv V).toLinearMap = contractLeft ℂ (TopExterior V) := rfl

@[simp] theorem topExteriorEvaluationEquiv_tmul
    (φ : Module.Dual ℂ (TopExterior V)) (v : TopExterior V) :
    topExteriorEvaluationEquiv V (φ ⊗ₜ[ℂ] v) = φ v := rfl

end Evaluation

section Cancellation
variable (V D : Type*)
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup D] [Module ℂ D]

/-- Evaluate the first dual factor against the last factor, retaining the second dual. -/
def dualTensorExteriorContraction :
    ((Module.Dual ℂ (TopExterior V) ⊗[ℂ] Module.Dual ℂ D) ⊗[ℂ]
      TopExterior V) ≃ₗ[ℂ] Module.Dual ℂ D :=
  (TensorProduct.rightComm ℂ (Module.Dual ℂ (TopExterior V))
    (Module.Dual ℂ D) (TopExterior V)).trans
    ((TensorProduct.congr (topExteriorEvaluationEquiv V)
      (LinearEquiv.refl ℂ (Module.Dual ℂ D))).trans
        (TensorProduct.lid ℂ (Module.Dual ℂ D)))

/-- The contraction is actual evaluation of the tensor-dual functional. -/
theorem dualTensorExteriorContraction_apply
    (w : Module.Dual ℂ (TopExterior V) ⊗[ℂ] Module.Dual ℂ D)
    (v : TopExterior V) (d : D) :
    dualTensorExteriorContraction V D (w ⊗ₜ[ℂ] v) d =
      TensorProduct.dualDistrib ℂ (TopExterior V) D w (v ⊗ₜ[ℂ] d) := by
  induction w using TensorProduct.induction_on with
  | zero =>
      simp only [TensorProduct.zero_tmul,
        LinearEquiv.map_zero (dualTensorExteriorContraction V D),
        LinearMap.map_zero (TensorProduct.dualDistrib ℂ (TopExterior V) D),
        LinearMap.zero_apply]
  | tmul f g =>
      simp only [dualTensorExteriorContraction, LinearEquiv.trans_apply,
        TensorProduct.rightComm_tmul, TensorProduct.congr_tmul,
        topExteriorEvaluationEquiv_tmul, LinearEquiv.refl_apply,
        TensorProduct.lid_tmul, LinearMap.smul_apply, smul_eq_mul,
        TensorProduct.dualDistrib_apply]
  | add x y hx hy =>
      rw [TensorProduct.add_tmul,
        LinearEquiv.map_add (dualTensorExteriorContraction V D),
        LinearMap.map_add (TensorProduct.dualDistrib ℂ (TopExterior V) D)]
      simpa only [LinearMap.add_apply] using congrArg₂ (fun a b : ℂ => a + b) hx hy

variable {V D} {C : Type*} [AddCommGroup C] [Module ℂ C]
  [FiniteDimensional ℂ D]

/-- Cancel the actual top exterior factor in a supplied row-determinant map. -/
def dualExteriorCancellation (γ : (TopExterior V ⊗[ℂ] D) ≃ₗ[ℂ] C) :
    (Module.Dual ℂ C ⊗[ℂ] TopExterior V) ≃ₗ[ℂ] Module.Dual ℂ D :=
  (TensorProduct.congr
    (γ.dualMap.trans (TensorProduct.dualDistribEquiv ℂ (TopExterior V) D).symm)
    (LinearEquiv.refl ℂ (TopExterior V))).trans
      (dualTensorExteriorContraction V D)

@[simp] theorem dualExteriorCancellation_apply
    (γ : (TopExterior V ⊗[ℂ] D) ≃ₗ[ℂ] C)
    (φ : Module.Dual ℂ C) (v : TopExterior V) (d : D) :
    dualExteriorCancellation γ (φ ⊗ₜ[ℂ] v) d = φ (γ (v ⊗ₜ[ℂ] d)) := by
  change dualTensorExteriorContraction V D
    (((TensorProduct.dualDistribEquiv ℂ (TopExterior V) D).symm
      (γ.dualMap φ)) ⊗ₜ[ℂ] v) d = _
  rw [dualTensorExteriorContraction_apply]
  change (TensorProduct.dualDistribEquiv ℂ (TopExterior V) D
    ((TensorProduct.dualDistribEquiv ℂ (TopExterior V) D).symm
      (γ.dualMap φ))) (v ⊗ₜ[ℂ] d) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The output functional is composition with the ORIGINAL row map and the given tensor vector. -/
theorem dualExteriorCancellation_tmul
    (γ : (TopExterior V ⊗[ℂ] D) ≃ₗ[ℂ] C)
    (φ : Module.Dual ℂ C) (v : TopExterior V) :
    dualExteriorCancellation γ (φ ⊗ₜ[ℂ] v) =
      φ.comp (γ.toLinearMap.comp (TensorProduct.mk ℂ (TopExterior V) D v)) := by
  apply LinearMap.ext
  intro d
  exact dualExteriorCancellation_apply γ φ v d

end Cancellation

section FiveTerm
variable {A0 B0 Q A1 B1 U V : Type*}
  [AddCommGroup A0] [Module ℂ A0] [AddCommGroup B0] [Module ℂ B0]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup A1] [Module ℂ A1]
  [AddCommGroup B1] [Module ℂ B1] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ B1] [FiniteDimensional ℂ V]

/-- Ordinary determinant insertion obtained from the three short exact row maps.

For `0 → A0 → B0 → Q → A1 → B1 → 0`, the caller constructs
`U = range(B0 → Q)` and `V = range(Q → A1)`, and supplies the canonical
exterior maps of those three exact rows. No desired insertion map is assumed.
-/
def fiveTermExteriorMap
    (α : (TopExterior A0 ⊗[ℂ] TopExterior U) ≃ₗ[ℂ] TopExterior B0)
    (β : (TopExterior U ⊗[ℂ] TopExterior V) ≃ₗ[ℂ] TopExterior Q)
    (γ : (TopExterior V ⊗[ℂ] TopExterior B1) ≃ₗ[ℂ] TopExterior A1) :
    (CohomologyLine A0 A1 ⊗[ℂ] TopExterior Q) ≃ₗ[ℂ] CohomologyLine B0 B1 :=
  (TensorProduct.congr (LinearEquiv.refl ℂ (CohomologyLine A0 A1)) β.symm).trans
    ((TensorProduct.tensorTensorTensorComm ℂ (TopExterior A0)
      (Module.Dual ℂ (TopExterior A1)) (TopExterior U) (TopExterior V)).trans
        (TensorProduct.congr α (dualExteriorCancellation γ)))

/-- Generator formula fixes the tensor order and the ordinary, ungraded sign convention. -/
theorem fiveTermExteriorMap_tmul
    (α : (TopExterior A0 ⊗[ℂ] TopExterior U) ≃ₗ[ℂ] TopExterior B0)
    (β : (TopExterior U ⊗[ℂ] TopExterior V) ≃ₗ[ℂ] TopExterior Q)
    (γ : (TopExterior V ⊗[ℂ] TopExterior B1) ≃ₗ[ℂ] TopExterior A1)
    (a : TopExterior A0) (φ : Module.Dual ℂ (TopExterior A1))
    (u : TopExterior U) (v : TopExterior V) :
    fiveTermExteriorMap α β γ ((a ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ] β (u ⊗ₜ[ℂ] v)) =
      α (a ⊗ₜ[ℂ] u) ⊗ₜ[ℂ]
        (φ.comp (γ.toLinearMap.comp
          (TensorProduct.mk ℂ (TopExterior V) (TopExterior B1) v))) := by
  simp only [fiveTermExteriorMap, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    LinearEquiv.symm_apply_apply, TensorProduct.tensorTensorTensorComm_tmul,
    dualExteriorCancellation_tmul]

end FiveTerm

/-- The rank-one quotient line is its first exterior power, canonically. -/
def topExteriorRankOneEquiv (Q : Type*) [AddCommGroup Q] [Module ℂ Q]
    (hQ : Module.finrank ℂ Q = 1) : TopExterior Q ≃ₗ[ℂ] Q := by
  change (⋀[ℂ]^(Module.finrank ℂ Q) Q) ≃ₗ[ℂ] Q
  rw [hQ]
  exact exteriorPower.oneEquiv ℂ Q

end ArithCoh.Archimedean.ComplexPointInsertion
