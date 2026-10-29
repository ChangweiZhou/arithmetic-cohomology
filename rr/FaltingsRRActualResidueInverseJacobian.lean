import FaltingsRRActualResiduePolynomialRelations
import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The two ORIGINAL inverse relations form an invertible Jacobian block.
Immediate consumer: Schur elimination identifies the produced native
polynomial Jacobian ideal with SAME original signed residue Jacobian ideal. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField MvPolynomial
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Projective ArithCoh.Geom
namespace ArithCoh.Faltings.RiemannRochConstruction
open ResidueJacobianCoordinates
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

/-- Private determinant elimination used on the actual original differential
rows: multiplying by its unit triangular differential-coordinate matrix
removes inverse columns without forming an inverse of the coefficient ring. -/
private theorem determinant_of_inverseDifferentialRows {R m n : Type}
    [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (U : Matrix n m R) (hzero : C + D * U = 0) :
    (Matrix.fromBlocks A B C D).det = (A + B * U).det * D.det := by
  have h := congrArg Matrix.det
    (Matrix.fromBlocks_multiply A B C D (1 : Matrix m m R) 0 U (1 : Matrix n n R))
  simp only [Matrix.mul_one,Matrix.mul_zero,add_zero,zero_add,hzero] at h
  rw [Matrix.det_mul,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,Matrix.det_one,
    one_mul,mul_one,Matrix.det_fromBlocks_zero₂₁] at h
  exact h

private theorem originalBasic_scalarTower
    (V : (space (𝓞 K) C.dimension).Opens)
    (g : Γ(space (𝓞 K) C.dimension,V)) :
    letI := ambientAlgebra C V
    letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
    IsScalarTower (𝓞 K) Γ(space (𝓞 K) C.dimension,V)
      Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen g) := by
  letI := ambientAlgebra C V
  letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
  apply IsScalarTower.of_algebraMap_eq
  intro r
  have h := (structureMap (𝓞 K) C.dimension).constToPresheaf.naturality
    (homOfLE ((space (𝓞 K) C.dimension).basicOpen_le g)).op
  have h' := congrArg (fun φ => φ.hom r) h
  simpa only [Functor.const_obj_obj,Functor.const_obj_map,Category.id_comp,
    CommRingCat.hom_comp,RingHom.coe_comp,Function.comp_apply] using h'

/-- The original standard PN presentation with its empty relation map. -/
def actualAmbientStandardPrePresentation (a : Fin (C.dimension + 1)) :
    letI := ambientAlgebra C (standardOpen (𝓞 K) C.dimension a)
    Algebra.PreSubmersivePresentation (𝓞 K)
      Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension a)
      {j : Fin (C.dimension + 1) // j ≠ a} PEmpty := by
  letI := ambientAlgebra C (standardOpen (𝓞 K) C.dimension a)
  exact { toPresentation := actualAmbientStandardPresentation C a
          map := PEmpty.elim
          map_inj := fun i => i.elim }

/-- The SAME first inverse presentation,retaining its actual chosen section. -/
def actualAmbientPrincipalPrePresentation (a : Fin (C.dimension + 1))
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension a)) :
    letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen f)
    Algebra.PreSubmersivePresentation (𝓞 K)
      Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f)
      (Unit ⊕ {j : Fin (C.dimension + 1) // j ≠ a}) (Unit ⊕ PEmpty) := by
  letI := ambientAlgebra C (standardOpen (𝓞 K) C.dimension a)
  letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen f)
  letI := originalBasic_scalarTower C _ f
  letI := (standardOpen_isAffine (𝓞 K) C.dimension a).isLocalization_basicOpen f
  exact (Algebra.PreSubmersivePresentation.localizationAway
    Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f) f).comp
      (actualAmbientStandardPrePresentation C a)

/-- The SAME two inverse rows,with relation maps selecting the original
inverse variables; no normalization of the chosen polynomial lifts is assumed. -/
def actualAmbientDoublePrincipalPrePresentation (a : Fin (C.dimension + 1))
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension a))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f)) :
    letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
    Algebra.PreSubmersivePresentation (𝓞 K)
      Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen g)
      (Unit ⊕ (Unit ⊕ {j : Fin (C.dimension + 1) // j ≠ a}))
      (Unit ⊕ (Unit ⊕ PEmpty)) := by
  let V := (space (𝓞 K) C.dimension).basicOpen f
  letI := ambientAlgebra C V
  letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
  letI := originalBasic_scalarTower C V g
  letI := ((standardOpen_isAffine (𝓞 K) C.dimension a).basicOpen f).isLocalization_basicOpen g
  exact (Algebra.PreSubmersivePresentation.localizationAway
    Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen g) g).comp
      (actualAmbientPrincipalPrePresentation C a f)

/-- Source identity: the inverse-block presentation uses EXACT published
original generators/relations/sections,not an independently chosen model. -/
theorem actualAmbientDoublePrincipalPrePresentation_forget
    (a : Fin (C.dimension + 1))
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension a))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f)) :
    letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
    (actualAmbientDoublePrincipalPrePresentation C a f g).toPresentation =
      actualAmbientDoublePrincipalPresentation C a f g := by
  letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
  rfl


private theorem originalStandard_jacobian (a : Fin (C.dimension + 1)) :
    letI := ambientAlgebra C (standardOpen (𝓞 K) C.dimension a)
    (actualAmbientStandardPrePresentation C a).jacobian = 1 := by
  classical
  letI := ambientAlgebra C (standardOpen (𝓞 K) C.dimension a)
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  simp

/-- Exact Jacobian of the original first inverse row. -/
theorem actualAmbientPrincipalPrePresentation_jacobian (a : Fin (C.dimension + 1))
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension a)) :
    letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen f)
    (actualAmbientPrincipalPrePresentation C a f).jacobian =
      (space (𝓞 K) C.dimension).presheaf.map
        (homOfLE ((space (𝓞 K) C.dimension).basicOpen_le f)).op f := by
  classical
  letI := ambientAlgebra C (standardOpen (𝓞 K) C.dimension a)
  letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen f)
  letI := originalBasic_scalarTower C _ f
  letI := (standardOpen_isAffine (𝓞 K) C.dimension a).isLocalization_basicOpen f
  change ((Algebra.PreSubmersivePresentation.localizationAway
    Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f) f).comp
      (actualAmbientStandardPrePresentation C a)).jacobian = _
  rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    originalStandard_jacobian,one_smul,
    Algebra.PreSubmersivePresentation.localizationAway_jacobian]
  rfl


/-- Exact inverse-block determinant: original f and g restricted to the
SAME doubly refined ambient chart. Chosen polynomial lifts are retained. -/
theorem actualAmbientDoublePrincipalPrePresentation_jacobian
    (a : Fin (C.dimension + 1))
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension a))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f)) :
    letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
    let r := (space (𝓞 K) C.dimension).presheaf.map
      (homOfLE ((space (𝓞 K) C.dimension).basicOpen_le g)).op
    (actualAmbientDoublePrincipalPrePresentation C a f g).jacobian =
      r ((space (𝓞 K) C.dimension).presheaf.map
        (homOfLE ((space (𝓞 K) C.dimension).basicOpen_le f)).op f) * r g := by
  classical
  let V := (space (𝓞 K) C.dimension).basicOpen f
  letI := ambientAlgebra C V
  letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
  letI := originalBasic_scalarTower C V g
  letI := ((standardOpen_isAffine (𝓞 K) C.dimension a).basicOpen f).isLocalization_basicOpen g
  change ((Algebra.PreSubmersivePresentation.localizationAway
    Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen g) g).comp
      (actualAmbientPrincipalPrePresentation C a f)).jacobian = _
  rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    actualAmbientPrincipalPrePresentation_jacobian,
    Algebra.PreSubmersivePresentation.localizationAway_jacobian,Algebra.smul_def]
  rfl

/-- Invertibility of the exact two-inverse block follows from the actual
principal localizations; no Jacobian unit is supplied. -/
theorem actualAmbientDoublePrincipalPrePresentation_jacobian_isUnit
    (a : Fin (C.dimension + 1))
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension a))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f)) :
    letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
    IsUnit (actualAmbientDoublePrincipalPrePresentation C a f g).jacobian := by
  let V := (space (𝓞 K) C.dimension).basicOpen f
  letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
  letI := (standardOpen_isAffine (𝓞 K) C.dimension a).isLocalization_basicOpen f
  letI := ((standardOpen_isAffine (𝓞 K) C.dimension a).basicOpen f).isLocalization_basicOpen g
  rw [actualAmbientDoublePrincipalPrePresentation_jacobian]
  have hf := IsLocalization.Away.algebraMap_isUnit (S := Γ(space (𝓞 K) C.dimension,V)) f
  have hg := IsLocalization.Away.algebraMap_isUnit
    (S := Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen g)) g
  exact (hf.map ((space (𝓞 K) C.dimension).presheaf.map
    (homOfLE ((space (𝓞 K) C.dimension).basicOpen_le g)).op).hom).mul hg

end ArithCoh.Faltings.RiemannRochConstruction
