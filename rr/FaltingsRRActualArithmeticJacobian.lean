import FaltingsRRActualResidueLCIChart
import RequestProject.Jorgenson.OmegaAdjKaehler.JacobianDerivation
import RequestProject.Archimedean.ProjectiveSignedExteriorCoordinates
import RequestProject.Archimedean.ProjectiveCoordinateSheafDifferentials

/-! Narrow adaptation of checked Jorgenson arithmetic Jacobian/basis bodies
(commit 502c56ba0), specialized to original Faltings atlas-list producers.
The broad legacy ExtAtlas imports duplicate publication source owners, so
this file obtains the ACTUAL equation ideal from the checked local LCI input.
Immediate consumer: actual Cartier residue Jacobian and minimal finite norm,
then approved line-bundle actualFaltingsRiemannRoch. No duality interface. -/
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.Jorgenson.OmegaAdjKaehler

namespace ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)

local notation "P" => space (𝓞 K) C.dimension
local notation "π" => structureMap (𝓞 K) C.dimension

private def residueIndexedEquations {B : Type} (g : List B) (n : ℕ)
    (h : g.length = n) : Fin n → B := h ▸ g.get

private theorem residueIndexedEquations_span {B : Type} [CommRing B]
    (g : List B) (n : ℕ) (h : g.length = n) :
    Ideal.span (Set.range (residueIndexedEquations g n h)) = Ideal.ofList g := by
  subst n
  change Ideal.span (Set.range g.get) = Ideal.ofList g
  rw [← ofList_ofFn_ideal, List.ofFn_get]

/-- The literal original atlas equation list, reindexed only by its length. -/
def residueAtlasEquationFamily (j : C.regularImmersion.ι) :
    Fin C.codimension → Γ(P, C.regularImmersion.U j) :=
  residueIndexedEquations (C.regularImmersion.equations j) C.codimension
    (C.regularImmersion.length j)

private theorem residueAtlasEquationFamily_span (j : C.regularImmersion.ι) :
    Ideal.span (Set.range (residueAtlasEquationFamily C j)) =
      Ideal.ofList (C.regularImmersion.equations j) :=
  residueIndexedEquations_span _ _ _

def residueAtlasEquationFamilyOn (j : C.regularImmersion.ι) {W : (P).Opens}
    (hj : W ≤ C.regularImmersion.U j) : Fin C.codimension → Γ(P,W) :=
  ((P).presheaf.map (homOfLE hj).op).hom ∘ residueAtlasEquationFamily C j

theorem residueAtlasEquationFamilyOn_ideal (j : C.regularImmersion.ι) {W : (P).Opens}
    (hW : IsAffineOpen W) (hj : W ≤ C.regularImmersion.U j) :
    Ideal.span (Set.range (residueAtlasEquationFamilyOn C j hj)) =
      RingHom.ker (C.embedding.app W).hom := by
  obtain ⟨hreg,hgen⟩ := ArithCoh.Faltings.RiemannRochConstruction.actualResidue_refinedAmbientEquations C j ⟨W,hW⟩ hj
  let ρ := ((P).presheaf.map (homOfLE hj).op).hom
  calc
    _ = (Ideal.span (Set.range (residueAtlasEquationFamily C j))).map ρ := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    _ = (Ideal.ofList (C.regularImmersion.equations j)).map ρ := by
      rw [residueAtlasEquationFamily_span]
    _ = _ := by rw [Ideal.map_ofList]; exact hgen

/-- The `𝓞 K`-algebra structure on ambient sections. -/
abbrev ambientAlgebra (W : (P).Opens) : Algebra (𝓞 K) Γ(P, W) := (π).sectionsAlgebra W

/-- The signed ambient volume on the module of Kähler differentials of `Γ(P, W)`. -/
def ambientVol (a : Fin (C.dimension + 1)) {W : (P).Opens} (ha : W ≤ standardOpen (𝓞 K) C.dimension a) :
    letI := ambientAlgebra C W
    ExteriorAlgebra.exteriorPower Γ(P, W) C.dimension (KaehlerDifferential (𝓞 K) Γ(P, W)) →ₗ[Γ(P, W)]
      Γ(P, W) :=
  letI := ambientAlgebra C W
  (projectiveSignedExteriorCoordinate (𝓞 K) C.dimension a ha).toLinearMap ∘ₗ
    exteriorPower.map C.dimension ((π).kaehlerToSectionsₗ W)

theorem ambientVol_ιMulti (a : Fin (C.dimension + 1)) {W : (P).Opens}
    (ha : W ≤ standardOpen (𝓞 K) C.dimension a)
    (v : Fin C.dimension → (letI := ambientAlgebra C W; KaehlerDifferential (𝓞 K) Γ(P, W))) :
    letI := ambientAlgebra C W
    ambientVol C a ha (exteriorPower.ιMulti Γ(P, W) C.dimension v) =
      projectiveSignedExteriorCoordinate (𝓞 K) C.dimension a ha
        (exteriorPower.ιMulti Γ(P, W) C.dimension (fun i => (π).kaehlerToSections W (v i))) := by
  letI := ambientAlgebra C W
  simp only [ambientVol, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    exteriorPower.map_apply_ιMulti]
  rfl

/-- The arithmetic adjunction (Jacobian) derivation of `Γ(P, W)`. -/
def ambientJacobian (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1)) {W : (P).Opens}
    (hj : W ≤ C.regularImmersion.U j) (ha : W ≤ standardOpen (𝓞 K) C.dimension a) :
    letI := ambientAlgebra C W
    Derivation (𝓞 K) Γ(P, W) Γ(P, W) :=
  letI := ambientAlgebra C W
  jacobianDerivation C.codimension_add_one (KaehlerDifferential.D (𝓞 K) Γ(P, W))
    (residueAtlasEquationFamilyOn C j hj) (ambientVol C a ha)

local instance : IsClosedImmersion C.embedding := C.closed

/-- It preserves the ideal of the curve. -/
theorem ambientJacobian_mem_ker (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1))
    {W : (P).Opens} (hW : IsAffineOpen W)
    (hj : W ≤ C.regularImmersion.U j) (ha : W ≤ standardOpen (𝓞 K) C.dimension a)
    {r : Γ(P, W)} (hr : C.embedding.app W r = 0) :
    C.embedding.app W (ambientJacobian C j a hj ha r) = 0 := by
  letI := ambientAlgebra C W
  have hI := residueAtlasEquationFamilyOn_ideal C j hW hj
  have hr' : r ∈ Ideal.span (Set.range (residueAtlasEquationFamilyOn C j hj)) := by
    rw [hI]; exact hr
  have := jacobianDerivation_mem_span C.codimension_add_one (KaehlerDifferential.D (𝓞 K) Γ(P, W))
    (residueAtlasEquationFamilyOn C j hj) (ambientVol C a ha) hr'
  rw [hI] at this
  exact this

/-- **Chart change**: the `PNTwist (-N-1)` cocycle. -/
theorem ambientJacobian_chart (j : C.regularImmersion.ι) (a b : Fin (C.dimension + 1))
    {W : (P).Opens} (hj : W ≤ C.regularImmersion.U j)
    (ha : W ≤ standardOpen (𝓞 K) C.dimension a) (hb : W ≤ standardOpen (𝓞 K) C.dimension b)
    (r : Γ(P, W)) :
    ambientJacobian C j a hj ha r =
      resO (le_inf ha hb)
        ((coordinatePowerCocycle (𝓞 K) C.dimension (-((C.dimension + 1 : ℕ) : ℤ))).transition a b) *
        ambientJacobian C j b hj hb r := by
  letI := ambientAlgebra C W
  simp only [ambientJacobian, jacobianDerivation_apply, ambientVol, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply]
  exact projectiveSignedExteriorCoordinate_cocycle (𝓞 K) C.dimension a b ha hb _


end ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates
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

end ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates
