import RequestProject.Mumford.FiniteNormSquare
import RequestProject.Deligne.ExteriorBaseChange

/-! Deligne6.1/7.4: scalar extension of the whole normalized exterior square.
The arrows are actual exterior base change, not just algebra-norm coefficients.
The later arithmetic receiver must still identify its SAME generic sections. -/
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open ArithCoh.Deligne
namespace ArithCoh.Mumford.FiniteNormSquare
variable {R S V W : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {n : ℕ}

/-- Ordered wedge coordinates commute with the actual exterior base change. -/
theorem detCoordinate_scalarExtension (b : Module.Basis (Fin n) R V)
    (x : ⋀[R]^n V) :
    detCoordinate (b.baseChange S) (extBCR S n x) =
      algebraMap R S (detCoordinate b x) := by
  have hx : x = detCoordinate b x • detVector b :=
    ((detCoordinate b).symm_apply_apply x).symm
  have hb : (fun i => (1 : S) ⊗ₜ[R] b i) = (b.baseChange S : Fin n → S ⊗[R] V) := by
    funext i
    exact (Module.Basis.baseChange_apply S b i).symm
  have hg : detCoordinate (b.baseChange S) (extBCR S n (detVector b)) = 1 := by
    rw [detVector, extBCR_ιMulti, hb, ← detVector, detCoordinate_detVector]
  calc
    _ = detCoordinate (b.baseChange S)
        (extBCR S n (detCoordinate b x • detVector b)) := congrArg _ (congrArg _ hx)
    _ = algebraMap R S (detCoordinate b x) := by
      rw [LinearMap.map_smul]
      change ((detCoordinate (b.baseChange S)).toLinearMap.restrictScalars R)
        (detCoordinate b x • extBCR S n (detVector b)) = _
      rw [LinearMap.map_smul]
      change detCoordinate b x • detCoordinate (b.baseChange S)
        (extBCR S n (detVector b)) = _
      rw [hg]
      simp only [Algebra.smul_def, mul_one]

/-- The SAME canonical two-exterior base-change map, specialized narrowly
from the accepted two-term determinant construction's bc2 formula. -/
def tensorExteriorScalarExtension :
    ((⋀[R]^n V) ⊗[R] (⋀[R]^n W)) →ₗ[R]
      ((⋀[S]^n (S ⊗[R] V)) ⊗[S] (⋀[S]^n (S ⊗[R] W))) :=
  TensorProduct.lift ((((TensorProduct.mk S (⋀[S]^n (S ⊗[R] V))
    (⋀[S]^n (S ⊗[R] W))).restrictScalars₁₂ R R)).compl₁₂ (extBCR S n) (extBCR S n))

@[simp] theorem tensorExteriorScalarExtension_tmul (x : ⋀[R]^n V) (y : ⋀[R]^n W) :
    tensorExteriorScalarExtension (S := S) (x ⊗ₜ[R] y) =
      extBCR S n x ⊗ₜ[S] extBCR S n y := rfl

/-- WHOLE tensor determinant coordinate square under scalar extension. -/
theorem tensorDetCoordinate_scalarExtension (b : Module.Basis (Fin n) R V)
    (c : Module.Basis (Fin n) R W) (z : (⋀[R]^n V) ⊗[R] (⋀[R]^n W)) :
    tensorDetCoordinate (b.baseChange S) (c.baseChange S)
      (tensorExteriorScalarExtension (S := S) z) =
      algebraMap R S (tensorDetCoordinate b c z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero, LinearEquiv.map_zero, RingHom.map_zero]
  | add x y hx hy => simp only [LinearMap.map_add, LinearEquiv.map_add, RingHom.map_add, hx, hy]
  | tmul x y =>
    simp only [tensorExteriorScalarExtension_tmul, tensorDetCoordinate_tmul,
      detCoordinate_scalarExtension, map_mul]

variable {B P Q : Type*} [CommRing B] [Algebra R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup Q] [Module B Q] [Module R Q] [IsScalarTower R B Q]

/-- The actual norm square followed by actual exterior scalar extension
has EXACTLY the extended source determinant coordinate on EVERY vector.
This is the whole-map normalization, with coefficient one. -/
theorem finiteNormSquare_scalarExtension_coordinate (b : Module.Basis (Fin n) R B)
    (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B)
    (z : (⋀[R]^n (P ⊗[B] Q)) ⊗[R] (⋀[R]^n B)) :
    tensorDetCoordinate ((frameBasis b e).baseChange S) ((frameBasis b f).baseChange S)
      (tensorExteriorScalarExtension (S := S) (finiteNormSquare b e f z)) =
    tensorDetCoordinate ((frameBasis b (tensorFrame e f)).baseChange S) (b.baseChange S)
      (tensorExteriorScalarExtension (S := S) z) := by
  rw [tensorDetCoordinate_scalarExtension, tensorDetCoordinate_scalarExtension,
    finiteNormSquare_coordinate]

end ArithCoh.Mumford.FiniteNormSquare
