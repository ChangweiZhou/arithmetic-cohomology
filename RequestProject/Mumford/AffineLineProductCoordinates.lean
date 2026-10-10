module

public import RequestProject.Mumford.AffineDiagonalGeometry
public import RequestProject.Mumford.AffineLineDiagonal
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! The actual affine-line self-product has a regular principal diagonal. -/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.AffineLineProductCoordinates

open AffineLineDiagonal

variable (R : Type*) [CommRing R]

def variableEquiv : Unit ⊕ Unit ≃ Option Unit where
  toFun := Sum.elim (fun _ => none) some
  invFun x := x.elim (Sum.inl ()) Sum.inr
  left_inv x := by rcases x with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl
  right_inv x := by cases x <;> rfl

/-- Actual coordinates on the coordinate ring of the scheme self-product. -/
def productCoordinates :
    LineRing R ⊗[R] LineRing R ≃ₐ[R] ProductRing R :=
  (MvPolynomial.tensorEquivSum R Unit Unit R).trans
    (MvPolynomial.renameEquiv R variableEquiv)

@[simp] theorem productCoordinates_first :
    productCoordinates R (MvPolynomial.X () ⊗ₜ[R] (1 : LineRing R)) =
      MvPolynomial.X none := by
  simp [productCoordinates, variableEquiv]

@[simp] theorem productCoordinates_second :
    productCoordinates R ((1 : LineRing R) ⊗ₜ[R] MvPolynomial.X ()) =
      MvPolynomial.X (some ()) := by
  simp [productCoordinates, variableEquiv]

/-- The actual tensor multiplication is the actual diagonal restriction. -/
theorem restriction_productCoordinates :
    (restriction R).comp (productCoordinates R).toAlgHom =
      (Algebra.TensorProduct.lmul' R : LineRing R ⊗[R] LineRing R →ₐ[R] LineRing R) := by
  apply Algebra.TensorProduct.ext
  · apply MvPolynomial.algHom_ext
    intro i
    cases i
    change restriction R (productCoordinates R (MvPolynomial.X () ⊗ₜ[R] 1)) = _
    simp [restriction]
  · apply MvPolynomial.algHom_ext
    intro i
    cases i
    change restriction R (productCoordinates R (1 ⊗ₜ[R] MvPolynomial.X ())) = _
    simp [restriction]

def diagonalEquation : LineRing R ⊗[R] LineRing R :=
  (productCoordinates R).symm (equation R)

/-- The actual geometric diagonal ideal is the principal difference ideal. -/
theorem diagonalIdeal_principal :
    KaehlerDifferential.ideal R (LineRing R) = Ideal.span {diagonalEquation R} := by
  ext t
  change Algebra.TensorProduct.lmul' R t = 0 ↔ _
  have ht := AlgHom.congr_fun (restriction_productCoordinates R) t
  rw [← ht]
  change productCoordinates R t ∈ RingHom.ker (restriction R).toRingHom ↔ _
  rw [restriction_kernel, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  have he : equation R = productCoordinates R (diagonalEquation R) :=
    ((productCoordinates R).apply_symm_apply _).symm
  rw [he]
  exact map_dvd_iff (productCoordinates R)

/-- Regularity is proved on the actual tensor coordinate ring, over every base. -/
theorem diagonalEquation_regular :
    diagonalEquation R ∈ nonZeroDivisors (LineRing R ⊗[R] LineRing R) := by
  have h := equation_regular R
  apply mem_nonZeroDivisors_iff.mpr
  constructor
  · intro t ht
    apply (productCoordinates R).injective
    rw [map_zero]
    apply (mem_nonZeroDivisors_iff.mp h).1
    have he := congrArg (productCoordinates R) ht
    simpa only [map_mul, map_zero, diagonalEquation, AlgEquiv.apply_symm_apply] using he
  · intro t ht
    apply (productCoordinates R).injective
    rw [map_zero]
    apply (mem_nonZeroDivisors_iff.mp h).2
    have he := congrArg (productCoordinates R) ht
    simpa only [map_mul, map_zero, diagonalEquation, AlgEquiv.apply_symm_apply] using he

end ArithCoh.Mumford.AffineLineProductCoordinates
