import FaltingsRRActualResiduePolynomialChart

/-! Native polynomial presentation of an ORIGINAL principal arithmetic
projective chart. Immediate consumer: compose with the original horizontal
LCI quotient to supply actual square presentation data to localized Tate
primitivity. No global standard-chart or finite principal-order premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField MvPolynomial
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Projective ArithCoh.Geom
namespace ArithCoh.Faltings.RiemannRochConstruction
open ResidueJacobianCoordinates
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

/-- The actual structural O_K action commutes with the actual restriction
from the original standard chart to its genuine principal open. -/
private theorem actualAmbientPrincipal_scalarTower (a : Fin (C.dimension + 1))
    (f : Γ(space (𝓞 K) C.dimension, standardOpen (𝓞 K) C.dimension a)) :
    letI := ambientAlgebra C (standardOpen (𝓞 K) C.dimension a)
    letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen f)
    IsScalarTower (𝓞 K)
      Γ(space (𝓞 K) C.dimension, standardOpen (𝓞 K) C.dimension a)
      Γ(space (𝓞 K) C.dimension, (space (𝓞 K) C.dimension).basicOpen f) := by
  letI := ambientAlgebra C (standardOpen (𝓞 K) C.dimension a)
  letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen f)
  apply IsScalarTower.of_algebraMap_eq
  intro r
  have h := (structureMap (𝓞 K) C.dimension).constToPresheaf.naturality
    (homOfLE ((space (𝓞 K) C.dimension).basicOpen_le f)).op
  have h' := congrArg (fun φ => φ.hom r) h
  simpa only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
    CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] using h'

/-- An actual principal arithmetic PN chart has the original coordinate
generators plus one inverse generator, with its genuine inverse relation.
The native structural scalars and restriction map are retained. -/
def actualAmbientPrincipalPresentation (a : Fin (C.dimension + 1))
    (f : Γ(space (𝓞 K) C.dimension, standardOpen (𝓞 K) C.dimension a)) :
    letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen f)
    Algebra.Presentation (𝓞 K)
      Γ(space (𝓞 K) C.dimension, (space (𝓞 K) C.dimension).basicOpen f)
      (Unit ⊕ {j : Fin (C.dimension + 1) // j ≠ a}) (Unit ⊕ PEmpty) := by
  letI := ambientAlgebra C (standardOpen (𝓞 K) C.dimension a)
  letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen f)
  letI := actualAmbientPrincipal_scalarTower C a f
  letI := (standardOpen_isAffine (𝓞 K) C.dimension a).isLocalization_basicOpen f
  exact (Algebra.Presentation.localizationAway
    Γ(space (𝓞 K) C.dimension, (space (𝓞 K) C.dimension).basicOpen f) f).comp
      (actualAmbientStandardPresentation C a)

end ArithCoh.Faltings.RiemannRochConstruction
