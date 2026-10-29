import FaltingsRRActualArithmeticJacobian
import RequestProject.Archimedean.ProjectiveCoordinatePolynomialEquiv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Extension.Presentation.Basic

/-! The ORIGINAL arithmetic PN standard chart is a polynomial algebra in
its actual coordinate sections. Immediate consumer: the actual localized
square-CI presentation required by the principal-order Tate primitivity and
SAME residue/Jacobian trace-dual norm. Existing checked geometric chart and
homogeneous-coordinate equivalences are reused; no transported base action
or assumed polynomial presentation is introduced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial HomogeneousLocalization
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Projective
namespace ArithCoh.Faltings.RiemannRochConstruction
open ResidueJacobianCoordinates
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

/-- The polynomial coordinates map to the actual sections of the original
standard arithmetic projective chart, over its native structural O_K action. -/
def actualAmbientPolynomialChartEquiv (a : Fin (C.dimension + 1)) :
    letI := ambientAlgebra C (standardOpen (𝓞 K) C.dimension a)
    MvPolynomial {j : Fin (C.dimension + 1) // j ≠ a} (𝓞 K) ≃ₐ[𝓞 K]
      Γ(space (𝓞 K) C.dimension, standardOpen (𝓞 K) C.dimension a) := by
  letI := ambientAlgebra C (standardOpen (𝓞 K) C.dimension a)
  let R := 𝓞 K
  let N := C.dimension
  let G := grading R N 0
  let H := Away (grading R N) (X a)
  letI algRG : Algebra R G := (constants R N).toAlgebra
  letI : SMul R G := algRG.toSMul
  letI algRH : Algebra R H := projectiveChartScalarAlgebra R N a
  letI : SMul R H := algRH.toSMul
  letI algGH : Algebra G H := inferInstance
  letI : SMul G H := algGH.toSMul
  letI : IsScalarTower R G H :=
    IsScalarTower.of_algebraMap_eq' (R := R) (S := G) (A := H) rfl
  let e : R ≃ₐ[R] G :=
    { __ := RingEquiv.ofBijective (constants R N) (constants_bijective R N)
      commutes' := fun _ => rfl }
  exact (MvPolynomial.mapAlgEquiv _ e).trans
    (((projectiveCoordinatePolynomialEquiv R N a).restrictScalars R).trans
      (projectiveChartSectionAlgEquiv R N a).symm)

/-- The equivalence uses the SAME original coordinate sections, not a
separately selected algebra generating family. -/
theorem actualAmbientPolynomialChartEquiv_X (a : Fin (C.dimension + 1))
    (j : {j : Fin (C.dimension + 1) // j ≠ a}) :
    letI := ambientAlgebra C (standardOpen (𝓞 K) C.dimension a)
    actualAmbientPolynomialChartEquiv C a (X j) =
      coordinateSection (𝓞 K) C.dimension a j.val := by
  letI := ambientAlgebra C (standardOpen (𝓞 K) C.dimension a)
  dsimp only [actualAmbientPolynomialChartEquiv, AlgEquiv.trans_apply]
  rw [MvPolynomial.mapAlgEquiv_apply, MvPolynomial.map_X,
    AlgEquiv.restrictScalars_apply, projectiveCoordinatePolynomialEquiv_X,
    projectiveChartSectionAlgEquiv_symm_coordinateFraction]

/-- Zero-relation polynomial presentation of the ORIGINAL standard chart.
Its coordinates are exactly the section coordinates above. -/
def actualAmbientStandardPresentation (a : Fin (C.dimension + 1)) :
    letI := ambientAlgebra C (standardOpen (𝓞 K) C.dimension a)
    Algebra.Presentation (𝓞 K)
      Γ(space (𝓞 K) C.dimension, standardOpen (𝓞 K) C.dimension a)
      {j : Fin (C.dimension + 1) // j ≠ a} PEmpty := by
  letI := ambientAlgebra C (standardOpen (𝓞 K) C.dimension a)
  let e := actualAmbientPolynomialChartEquiv C a
  let v : {j : Fin (C.dimension + 1) // j ≠ a} →
      Γ(space (𝓞 K) C.dimension, standardOpen (𝓞 K) C.dimension a) := fun j => e (X j)
  have hv : MvPolynomial.aeval v = e.toAlgHom := by
    ext j
    simp only [MvPolynomial.aeval_X, v]
    rfl
  let G := Algebra.Generators.ofSurjective v (by rw [hv]; exact e.surjective)
  refine { toGenerators := G
           relation := PEmpty.elim
           span_range_relation_eq_ker := ?_ }
  simp only [Set.range_eq_empty, Ideal.span_empty]
  rw [G.ker_eq_ker_aeval_val]
  change ⊥ = RingHom.ker (MvPolynomial.aeval v)
  rw [hv]
  exact ((RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective).symm

theorem actualAmbientStandardPresentation_val (a : Fin (C.dimension + 1))
    (j : {j : Fin (C.dimension + 1) // j ≠ a}) :
    letI := ambientAlgebra C (standardOpen (𝓞 K) C.dimension a)
    (actualAmbientStandardPresentation C a).val j =
      coordinateSection (𝓞 K) C.dimension a j.val := by
  letI := ambientAlgebra C (standardOpen (𝓞 K) C.dimension a)
  change actualAmbientPolynomialChartEquiv C a (X j) = _
  exact actualAmbientPolynomialChartEquiv_X C a j

end ArithCoh.Faltings.RiemannRochConstruction
