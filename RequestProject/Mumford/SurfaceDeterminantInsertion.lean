module

public import RequestProject.DRR.PairingMaps.ExactModels
public import RequestProject.SerreLambda.IntegralDualLatticeCoordinates

/-!
# Integral determinant insertion retaining the surface degree

A three-term model has its actual differentials, finite projective terms,
and determinant data in all three degrees. Its determinant line is
`(D₀ ⊗ D₁ᵛ) ⊗ D₂`; the degree-two factor is retained. Three genuine exact
rows construct its insertion map from the existing row determinant maps.
Projectivity supplies integral sections and the proved one-term independence
eliminates their effect on the resulting integral line map.

The tensor regrouping carries the explicit determinant sign
`(-1)^(a₁ c₀ + a₂ c₀ + a₂ c₁)`. Coordinate maps use the original fractional
lattices, multiplication, and the actual dual evaluation identification.
This file does not assert geometric model existence or invariance under
arbitrary three-term quasi-isomorphisms.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

universe u v w

namespace ArithCoh.Mumford.SurfaceDeterminantInsertion

open SerreLambda DRR.InsertionMaps

section Lines

variable {R : Type u} [CommRing R] {K : Type v} [Field K]
  [Algebra R K] [FaithfulSMul R K]

/-- The actual three-term determinant line, with the ordinary dual in degree
one and the actual positive determinant factor in degree two. -/
abbrev SurfaceLine (I0 I1 I2 : (Submodule R K)ˣ) :=
  LambdaLine I0 I1 ⊗[R] I2

/-- Its exact lattice coordinates, retaining all three original lattices. -/
def surfaceCoordinates (I0 I1 I2 : (Submodule R K)ˣ) :
    SurfaceLine I0 I1 I2 ≃ₗ[R] ((I0 * I1⁻¹) * I2 : (Submodule R K)ˣ) :=
  (TensorProduct.congr (lambdaLatticeEquiv I0 I1) (LinearEquiv.refl R I2)).trans
    (Submodule.tensorEquivMul (I0 * I1⁻¹) I2)

@[simp] theorem surfaceCoordinates_tmul (I0 I1 I2 : (Submodule R K)ˣ)
    (x : LambdaLine I0 I1) (z : (I2 : Submodule R K)) :
    (surfaceCoordinates I0 I1 I2 (x ⊗ₜ[R] z) : K) =
      (lambdaLatticeEquiv I0 I1 x : K) * z := rfl

/-- The degree-one contribution is the actual inverse-lattice coordinate of
the dual form; it is not a discarded cokernel or a rank-only replacement. -/
theorem surfaceCoordinates_evaluation (I0 I1 I2 : (Submodule R K)ˣ)
    (x : (I0 : Submodule R K)) (φ : Module.Dual R I1)
    (z : (I2 : Submodule R K)) :
    (surfaceCoordinates I0 I1 I2 ((x ⊗ₜ[R] φ) ⊗ₜ[R] z) : K) =
      ((x : K) * ((inverseLatticeDual I1).symm φ : K)) * z := rfl

end Lines

variable {R : Type u} [CommRing R] {K : Type v} [Field K] [Algebra R K]

/-- An actual three-term finite projective model. All integral terms and both
differentials are present, including the final degree-two term. -/
structure IntegralSurfaceModel (R : Type u) [CommRing R] (K : Type v) [Field K]
    [Algebra R K] extends DRR.PairingMaps.IntegralModel.{u,v,w} R K where
  term2 : ModuleCat.{w} R
  differential12 : term1 →ₗ[R] term2
  square_zero : differential12 ∘ₗ differential = 0
  frame2 : IntegralDeterminantData R K term2
  finite0 : Module.Finite R term0
  finite1 : Module.Finite R term1
  finite2 : Module.Finite R term2
  projective0 : Module.Projective R term0
  projective1 : Module.Projective R term1
  projective2 : Module.Projective R term2

namespace IntegralSurfaceModel

/-- The actual determinant tensor line of the three-term model. -/
abbrev line (M : IntegralSurfaceModel.{u,v,w} R K) :=
  SurfaceLine M.frame0.lattice M.frame1.lattice M.frame2.lattice

variable [FaithfulSMul R K]

def coordinates (M : IntegralSurfaceModel.{u,v,w} R K) :
    M.line ≃ₗ[R] ((M.frame0.lattice * M.frame1.lattice⁻¹) * M.frame2.lattice :
      (Submodule R K)ˣ) :=
  surfaceCoordinates M.frame0.lattice M.frame1.lattice M.frame2.lattice

instance lineInvertible (M : IntegralSurfaceModel.{u,v,w} R K) :
    Module.Invertible R M.line := Module.Invertible.congr M.coordinates.symm

end IntegralSurfaceModel

/-- Actual degreewise exact rows, commuting with both differentials. There is
no assumed determinant comparison and no degree-two vanishing premise. -/
structure ExactSurfaceRows (A B C : IntegralSurfaceModel.{u,v,w} R K)
    extends ExactTwoTerm A.differential B.differential C.differential where
  row2 : ExactRow R A.term2 B.term2 C.term2
  square_i12 : row2.i ∘ₗ A.differential12 = B.differential12 ∘ₗ row1.i
  square_q12 : row2.q ∘ₗ B.differential12 = C.differential12 ∘ₗ row1.q

section Insertion

variable [FaithfulSMul R K]
  (A B C : IntegralSurfaceModel.{u,v,w} R K) (E : ExactSurfaceRows A B C)

/-- The rows in degrees zero and two contribute their determinants; degree
one contributes its inverse determinant. -/
def insertionScalar (s0 : E.row0.Section) (s1 : E.row1.Section) (s2 : E.row2.Section) : K :=
  DRR.InsertionMaps.insertionScalar A.frame0 A.frame1 B.frame0 B.frame1 C.frame0 C.frame1
    E.toExactTwoTerm s0 s1 * rowScalar A.frame2 B.frame2 C.frame2 E.row2 s2

omit [FaithfulSMul R K] in
theorem insertionScalar_ne_zero (s0 : E.row0.Section) (s1 : E.row1.Section)
    (s2 : E.row2.Section) : insertionScalar A B C E s0 s1 s2 ≠ 0 :=
  mul_ne_zero
    (DRR.InsertionMaps.insertionScalar_ne_zero A.frame0 A.frame1 B.frame0 B.frame1
      C.frame0 C.frame1 E.toExactTwoTerm s0 s1)
    (rowScalar_ne_zero A.frame2 B.frame2 C.frame2 E.row2 s2)

omit [FaithfulSMul R K] in
theorem insertionScalar_section_independent (s0 t0 : E.row0.Section)
    (s1 t1 : E.row1.Section) (s2 t2 : E.row2.Section) :
    insertionScalar A B C E t0 t1 t2 = insertionScalar A B C E s0 s1 s2 := by
  unfold insertionScalar DRR.InsertionMaps.insertionScalar
  rw [rowScalar_section_independent A.frame0 B.frame0 C.frame0 E.row0 s0 t0,
    rowScalar_section_independent A.frame1 B.frame1 C.frame1 E.row1 s1 t1,
    rowScalar_section_independent A.frame2 B.frame2 C.frame2 E.row2 s2 t2]

/-- The full regrouping sign, including the crossings of degree two with
the right-hand degrees zero and one. -/
def signExponent : ℕ :=
  A.frame1.rank * C.frame0.rank + A.frame2.rank * (C.frame0.rank + C.frame1.rank)

omit [FaithfulSMul R K] in
theorem signExponent_expanded : signExponent A C =
    A.frame1.rank * C.frame0.rank + A.frame2.rank * C.frame0.rank +
      A.frame2.rank * C.frame1.rank := by
  simp [signExponent, Nat.mul_add, Nat.add_assoc]

/-- Construct the actual three-term insertion from the two lower row maps
and the actual degree-two row determinant map. The additional shuffle sign
is an integral unit applied to the resulting actual tensor line. -/
def insert (s0 : E.row0.Section) (s1 : E.row1.Section) (s2 : E.row2.Section) :
    A.line ⊗[R] C.line ≃ₗ[R] B.line :=
  ((TensorProduct.tensorTensorTensorComm R
      (LambdaLine A.frame0.lattice A.frame1.lattice) A.frame2.lattice
      (LambdaLine C.frame0.lattice C.frame1.lattice) C.frame2.lattice).trans
    (TensorProduct.congr
      (twoTermInsertionMap A.frame0 A.frame1 B.frame0 B.frame1 C.frame0 C.frame1
        E.toExactTwoTerm s0 s1)
      (rowDeterminantMap A.frame2 B.frame2 C.frame2 E.row2 s2))).trans
    (LinearEquiv.smulOfUnit
      ((-1 : Rˣ) ^ (A.frame2.rank * (C.frame0.rank + C.frame1.rank))))

/-- The exact original-lattice coordinate formula, including the final row
determinant, the degree-one dual and every regrouping sign. -/
theorem insert_coordinate (s0 : E.row0.Section) (s1 : E.row1.Section)
    (s2 : E.row2.Section)
    (x : LambdaLine A.frame0.lattice A.frame1.lattice)
    (u2 : (A.frame2.lattice : Submodule R K))
    (y : LambdaLine C.frame0.lattice C.frame1.lattice)
    (v2 : (C.frame2.lattice : Submodule R K)) :
    (B.coordinates
      (insert A B C E s0 s1 s2 ((x ⊗ₜ[R] u2) ⊗ₜ[R] (y ⊗ₜ[R] v2))) : K) =
      (insertionScalar A B C E s0 s1 s2 * (-1 : K) ^ signExponent A C) *
        ((A.coordinates (x ⊗ₜ[R] u2) : K) * (C.coordinates (y ⊗ₜ[R] v2) : K)) := by
  change (B.coordinates
    (((-1 : R) ^ (A.frame2.rank * (C.frame0.rank + C.frame1.rank))) •
      (twoTermInsertionMap A.frame0 A.frame1 B.frame0 B.frame1 C.frame0 C.frame1
          E.toExactTwoTerm s0 s1 (x ⊗ₜ[R] y) ⊗ₜ[R]
        rowDeterminantMap A.frame2 B.frame2 C.frame2 E.row2 s2 (u2 ⊗ₜ[R] v2))) : K) = _
  rw [LinearEquiv.map_smul]
  change ((-1 : R) ^ (A.frame2.rank * (C.frame0.rank + C.frame1.rank))) •
    (B.coordinates
      (twoTermInsertionMap A.frame0 A.frame1 B.frame0 B.frame1 C.frame0 C.frame1
          E.toExactTwoTerm s0 s1 (x ⊗ₜ[R] y) ⊗ₜ[R]
        rowDeterminantMap A.frame2 B.frame2 C.frame2 E.row2 s2 (u2 ⊗ₜ[R] v2)) : K) = _
  rw [Algebra.smul_def, map_pow, map_neg, map_one]
  simp only [IntegralSurfaceModel.coordinates, surfaceCoordinates_tmul,
    twoTermInsertionMap_coordinate, rowDeterminantMap_coordinate]
  change (-1 : K) ^ (A.frame2.rank * (C.frame0.rank + C.frame1.rank)) *
    ((DRR.InsertionMaps.insertionScalar A.frame0 A.frame1 B.frame0 B.frame1 C.frame0 C.frame1
        E.toExactTwoTerm s0 s1 * (-1 : K) ^ (A.frame1.rank * C.frame0.rank)) *
      ((lambdaLatticeEquiv A.frame0.lattice A.frame1.lattice x : K) *
        (lambdaLatticeEquiv C.frame0.lattice C.frame1.lattice y : K)) *
      (rowScalar A.frame2 B.frame2 C.frame2 E.row2 s2 * ((u2 : K) * v2))) = _
  rw [insertionScalar, signExponent, pow_add]
  ring

/-- Independence of all three integral sections, as equality of the actual
tensor/dual line maps, follows from the existing exact-row determinants. -/
theorem insert_section_independent (s0 t0 : E.row0.Section)
    (s1 t1 : E.row1.Section) (s2 t2 : E.row2.Section) :
    insert A B C E t0 t1 t2 = insert A B C E s0 s1 s2 := by
  unfold insert
  rw [twoTermInsertionMap_section_independent A.frame0 A.frame1 B.frame0 B.frame1
    C.frame0 C.frame1 E.toExactTwoTerm s0 t0 s1 t1,
    rowDeterminantMap_section_independent A.frame2 B.frame2 C.frame2 E.row2 s2 t2]

/-- Projectivity of the actual quotient terms supplies the integral sections.
No section, determinant comparison or cohomology vanishing is an input. -/
def canonicalInsert : A.line ⊗[R] C.line ≃ₗ[R] B.line := by
  letI := C.projective0
  letI := C.projective1
  letI := C.projective2
  exact insert A B C E E.row0.chooseSection E.row1.chooseSection E.row2.chooseSection

theorem canonicalInsert_eq_insert (s0 : E.row0.Section) (s1 : E.row1.Section)
    (s2 : E.row2.Section) : canonicalInsert A B C E = insert A B C E s0 s1 s2 := by
  unfold canonicalInsert
  exact insert_section_independent A B C E s0 _ s1 _ s2 _

end Insertion

end ArithCoh.Mumford.SurfaceDeterminantInsertion
