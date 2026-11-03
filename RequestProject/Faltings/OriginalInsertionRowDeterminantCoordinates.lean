import RequestProject.Faltings.OriginalInsertionWeightedDeterminant

/-! Literal determinant coordinates of the three retained original row splits.
No section, frame, or image map is chosen again. These identities feed the
checked rowScalar base-change theorem; they do not assert its four arrow squares. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped TensorProduct Classical
local macro "rowFirst%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionFirstMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "rowLast%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionLastMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "rowMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "rowActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

theorem originalFirstDeterminantScalar_matrix :
    determinantScalar ((rowFirst% originalFirstProductBasis) C E N hN)
      ((rowFirst% originalFirstB0basis) C N hN) (originalImageFirstGenericSplit C E N hN) =
        ((rowFirst% originalFirstMatrix) C E N hN).det := by
  symm
  unfold determinantScalar
  rw [Basis.det_apply]
  apply congrArg Matrix.det
  ext j k
  exact LinearMap.toMatrix_apply _ _ _ j k

theorem originalLastDeterminantScalar_matrix :
    determinantScalar ((rowLast% originalLastProductBasis) C E N hN)
      ((rowLast% originalLastAfbasis) C E N hN) (originalLastGenericSplit C E N hN) =
        ((rowLast% originalLastMatrix) C E N hN).det := by
  symm
  unfold determinantScalar
  rw [Basis.det_apply]
  apply congrArg Matrix.det
  ext j k
  exact LinearMap.toMatrix_apply _ _ _ j k

theorem originalMiddleDeterminantScalar_matrix :
    letI := (rowActual% actualMiddleQ_finite) C E N hN
    letI := (rowActual% actualMiddleQ_projective) C E N hN
    determinantScalar ((rowMiddle% originalMiddleProductBasis) C E N hN)
      ((rowMiddle% originalMiddleQbasis) C E N hN) ((rowMiddle% originalMiddleGenericSplit) C E N hN) =
        ((rowMiddle% originalMiddleMatrix) C E N hN).det := by
  letI := (rowActual% actualMiddleQ_finite) C E N hN
  letI := (rowActual% actualMiddleQ_projective) C E N hN
  symm
  unfold determinantScalar
  rw [Basis.det_apply]
  apply congrArg Matrix.det
  ext j k
  exact LinearMap.toMatrix_apply _ _ _ j k

/-- Exactly the first-times-last-over-middle expression produced by the
three existing image-row coordinate evaluations. -/
theorem originalInsertionGenericRowScalar_detCoordinates :
    letI := (rowActual% actualMiddleQ_finite) C E N hN
    letI := (rowActual% actualMiddleQ_projective) C E N hN
    determinantScalar ((rowFirst% originalFirstProductBasis) C E N hN)
        ((rowFirst% originalFirstB0basis) C N hN) (originalImageFirstGenericSplit C E N hN) *
      determinantScalar ((rowLast% originalLastProductBasis) C E N hN)
        ((rowLast% originalLastAfbasis) C E N hN) (originalLastGenericSplit C E N hN) /
      determinantScalar ((rowMiddle% originalMiddleProductBasis) C E N hN)
        ((rowMiddle% originalMiddleQbasis) C E N hN)
        ((rowMiddle% originalMiddleGenericSplit) C E N hN) =
      originalInsertionGenericRowScalar C E N hN := by
  letI := (rowActual% actualMiddleQ_finite) C E N hN
  letI := (rowActual% actualMiddleQ_projective) C E N hN
  rw [originalFirstDeterminantScalar_matrix, originalLastDeterminantScalar_matrix,
    originalMiddleDeterminantScalar_matrix]
  rfl

#print axioms originalFirstDeterminantScalar_matrix
#print axioms originalLastDeterminantScalar_matrix
#print axioms originalMiddleDeterminantScalar_matrix
#print axioms originalInsertionGenericRowScalar_detCoordinates
end ArithCoh.Faltings.RiemannRochConstruction
