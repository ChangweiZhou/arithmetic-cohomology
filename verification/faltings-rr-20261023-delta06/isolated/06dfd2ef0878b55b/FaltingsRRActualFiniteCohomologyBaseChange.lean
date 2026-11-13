import FaltingsRRActualConeScalarExtension
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms

/-! PRIVATE SOURCE ASSEMBLY. Apply Mathlib's actual flat kernel
and right-exact cokernel maps to the original finite differential. These are
the receiver maps for the integral-cone square, not new cohomology models. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  (d : P0 →ₗ[R] P1)

def originalFiniteH0BaseChange [Module.Flat R F] :
    (F ⊗[R] TwoTermH0 d) ≃ₗ[F] TwoTermH0 (d.baseChange F) :=
  LinearMap.tensorKerEquiv F F d

@[simp] theorem originalFiniteH0BaseChange_tmul [Module.Flat R F]
    (z : F) (x : TwoTermH0 d) :
    (originalFiniteH0BaseChange d (z ⊗ₜ[R] x) : F ⊗[R] P0) = z ⊗ₜ[R] (x : P0) := rfl

private theorem originalFiniteH1BaseChange_ker :
    LinearMap.ker (((LinearMap.range d).mkQ).baseChange F) =
      LinearMap.range (d.baseChange F) := by
  have hex : Function.Exact d (LinearMap.range d).mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  have hb := _root_.lTensor_exact F (f := d) (g := (LinearMap.range d).mkQ) hex
    (Submodule.mkQ_surjective (LinearMap.range d))
  ext x
  exact hb x

def originalFiniteH1BaseChange :
    TwoTermH1 (d.baseChange F) ≃ₗ[F] F ⊗[R] TwoTermH1 d :=
  (Submodule.quotEquivOfEq _ _ (originalFiniteH1BaseChange_ker (F := F) d).symm).trans
    (LinearMap.quotKerEquivOfSurjective (((LinearMap.range d).mkQ).baseChange F)
      (LinearMap.lTensor_surjective F (Submodule.mkQ_surjective (LinearMap.range d))))

@[simp] theorem originalFiniteH1BaseChange_mk_tmul (z : F) (x : P1) :
    originalFiniteH1BaseChange d (Submodule.Quotient.mk (z ⊗ₜ[R] x)) =
      z ⊗ₜ[R] (Submodule.Quotient.mk x : TwoTermH1 d) := rfl

variable {d} {d' : Q0 →ₗ[R] Q1} (u : TwoTermHom d d')

theorem originalFiniteH0BaseChange_naturality [Module.Flat R F]
    (x : F ⊗[R] TwoTermH0 d) :
    (originalConeScalarExtensionHom (F := F) u).H0map (originalFiniteH0BaseChange d x) =
      originalFiniteH0BaseChange d' ((u.H0map.baseChange F) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z x =>
      apply Subtype.ext
      simp only [originalFiniteH0BaseChange_tmul, LinearMap.baseChange_tmul,
        originalConeScalarExtensionHom, TwoTermHom.H0map]
      rfl

theorem originalFiniteH1BaseChange_naturality
    (x : TwoTermH1 (d.baseChange F)) :
    originalFiniteH1BaseChange d'
      ((originalConeScalarExtensionHom (F := F) u).H1map x) =
      (u.H1map.baseChange F) (originalFiniteH1BaseChange d x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [Submodule.Quotient.mk_zero,map_zero]
    | add x y hx hy =>
        simpa only [Submodule.Quotient.mk_add,map_add] using congrArg₂ (·+·) hx hy
    | tmul z x =>
        simp only [TwoTermHom.H1map_mk, originalConeScalarExtensionHom,
          LinearMap.baseChange_tmul, originalFiniteH1BaseChange_mk_tmul]

end ArithCoh.Faltings.RiemannRochConstruction
