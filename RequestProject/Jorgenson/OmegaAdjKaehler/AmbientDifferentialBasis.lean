import RequestProject.Jorgenson.OmegaAdjKaehler.ArithmeticJacobian
import RequestProject.Archimedean.ProjectiveCoordinateSheafDifferentials

/-! Actual ambient Kähler bases on affine opens of projective charts, with
the exact signed-volume normalization used by the adjunction Jacobian. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.Archimedean
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K] (C : ArithCoh.RelativeCanonical.LCIProjectiveFlatRelativeCurve K)
local notation "P" => space (𝓞 K) C.dimension
local notation "π" => structureMap (𝓞 K) C.dimension
local instance ambientBasisAlgebra (W : (P).Opens) : Algebra (𝓞 K) Γ(P, W) := ambientAlgebra C W

/-- The canonical affine comparison of actual algebraic differentials and
sections of the original ambient Kähler sheaf. -/
def ambientDifferentialSectionsEquiv (W : (P).Opens) (hW : IsAffineOpen W) :
    KaehlerDifferential (𝓞 K) Γ(P, W) ≃ₗ[Γ(P, W)] Γ((π).kaehler, W) :=
  LinearEquiv.ofBijective ((π).kaehlerToSectionsₗ W)
    (Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen (π) hW)

/-- A genuine basis of the ambient section-ring differential module, on
EVERY affine subopen of the original standard chart. -/
def ambientDifferentialBasis {W : (P).Opens} (hW : IsAffineOpen W)
    (a : Fin (C.dimension + 1)) (ha : W ≤ standardOpen (𝓞 K) C.dimension a) :
    Module.Basis (Fin C.dimension) Γ(P, W) (KaehlerDifferential (𝓞 K) Γ(P, W)) :=
  (projectiveCoordinateSheafBasis (𝓞 K) C.dimension a ha).map
    (ambientDifferentialSectionsEquiv C W hW).symm

/-- Its vectors are the universal derivatives of the actual restricted
projective coordinates, with coefficient exactly one. -/
lemma ambientDifferentialBasis_apply {W : (P).Opens} (hW : IsAffineOpen W)
    (a : Fin (C.dimension + 1)) (ha : W ≤ standardOpen (𝓞 K) C.dimension a)
    (i : Fin C.dimension) :
    ambientDifferentialBasis C hW a ha i = KaehlerDifferential.D (𝓞 K) Γ(P, W)
      (ArithCoh.Geom.resO ha (coordinateSection (𝓞 K) C.dimension a (a.succAbove i))) := by
  apply (ambientDifferentialSectionsEquiv C W hW).injective
  change (ambientDifferentialSectionsEquiv C W hW)
    ((ambientDifferentialSectionsEquiv C W hW).symm
      (projectiveCoordinateSheafBasis (𝓞 K) C.dimension a ha i)) = _
  rw [LinearEquiv.apply_symm_apply, projectiveCoordinateSheafBasis_apply,
    projectiveCoordinateDifferentialSection_restrict]
  rfl

/-- The signed Euler-sequence convention is retained on the actual
ordered differential basis; the ambient volume sends it to `(-1)^a`. -/
lemma ambientVol_basis {W : (P).Opens} (hW : IsAffineOpen W)
    (a : Fin (C.dimension + 1)) (ha : W ≤ standardOpen (𝓞 K) C.dimension a) :
    ambientVol C a ha (exteriorPower.ιMulti Γ(P, W) C.dimension
      (ambientDifferentialBasis C hW a ha)) = (-1 : Γ(P, W)) ^ a.val := by
  rw [ambientVol_ιMulti]
  have hb : (fun i => (π).kaehlerToSections W (ambientDifferentialBasis C hW a ha i)) =
      projectiveCoordinateSheafBasis (𝓞 K) C.dimension a ha := by
    funext i
    exact (ambientDifferentialSectionsEquiv C W hW).apply_symm_apply _
  rw [hb, projectiveSignedExteriorCoordinate_apply]
  change (-1 : Γ(P, W)) ^ a.val *
    topExteriorBasisCoordinate (projectiveCoordinateSheafBasis (𝓞 K) C.dimension a ha)
      (exteriorPower.ιMulti Γ(P, W) C.dimension
        (projectiveCoordinateSheafBasis (𝓞 K) C.dimension a ha)) = _
  rw [topExteriorBasisCoordinate_wedge, mul_one]

/-- Every Jacobian wedge is the signed determinant in these actual
ambient coordinates, preparing its residue-field nondegeneracy test. -/
lemma ambientVol_eq_signed_det {W : (P).Opens} (hW : IsAffineOpen W)
    (a : Fin (C.dimension + 1)) (ha : W ≤ standardOpen (𝓞 K) C.dimension a)
    (v : Fin C.dimension → KaehlerDifferential (𝓞 K) Γ(P, W)) :
    ambientVol C a ha (exteriorPower.ιMulti Γ(P, W) C.dimension v) =
      (-1 : Γ(P, W)) ^ a.val * (ambientDifferentialBasis C hW a ha).det v := by
  rw [topExterior_basis_expansion (ambientDifferentialBasis C hW a ha) v,
    map_smul, ambientVol_basis, smul_eq_mul, mul_comm]

end ArithCoh.Jorgenson.OmegaAdjKaehler
