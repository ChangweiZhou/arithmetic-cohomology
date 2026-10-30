import FaltingsRRActualArithmeticJacobian
import FaltingsRRActualConormalEquationTransport

/-! Narrow arithmetic interface for reusing the accepted SAME-global-e
normalization against the actual native residue operators. Immediate consumer:
original differential coefficient / actual Cartier Jacobian in the canonical
point metric. This does not construct another global map or assume map
compatibility. The literal quotient-first Jacobian formula is checked below.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Geom
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
export ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates (ambientAlgebra ambientVol ambientJacobian ambientVol_ιMulti ambientJacobian_mem_ker ambientJacobian_chart ambientDifferentialSectionsEquiv ambientDifferentialBasis ambientDifferentialBasis_apply ambientVol_basis ambientVol_eq_signed_det)
private def originalFixedEquationFamily {B : Type} (g : List B) (n : ℕ)
    (h : g.length = n) : Fin n → B := h ▸ g.get

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
local notation "P" => space (𝓞 K) C.dimension


/-- SAME original list, SAME signed PN volume, SAME quotient-first order.
There is no transition scalar or Jacobian compatibility premise. -/
theorem ambientJacobian_original_formula
    (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1)) {W : (P).Opens}
    (hj : W ≤ C.regularImmersion.U j)
    (ha : W ≤ standardOpen (𝓞 K) C.dimension a) :
    letI := ambientAlgebra C W
    ambientJacobian C j a hj ha =
      jacobianDerivation C.codimension_add_one (KaehlerDifferential.D (𝓞 K) Γ(P,W))
        (((P).presheaf.map (homOfLE hj).op).hom ∘
          (originalFixedEquationFamily (C.regularImmersion.equations j) C.codimension
            (C.regularImmersion.length j)))
        (ambientVol C a ha) := by
  rfl


/-- Matrix is PRODUCED by the already checked actual original conormal
normalization,not by importing generic Yoneda/Ext infrastructure. -/
def nativeAtlasEquationMatrix (j k : C.regularImmersion.ι) {W : (P).Opens}
    (hW : IsAffineOpen W) (hj : W ≤ C.regularImmersion.U j) (hk : W ≤ C.regularImmersion.U k) :
    Matrix (Fin C.codimension) (Fin C.codimension) Γ(P,W) :=
  (ArithCoh.Faltings.RiemannRochConstruction.actualConormalEquationMatrix_exists C j k ⟨W,hW⟩ hj hk).choose

theorem nativeAtlasEquationMatrix_spec (j k : C.regularImmersion.ι) {W : (P).Opens}
    (hW : IsAffineOpen W) (hj : W ≤ C.regularImmersion.U j) (hk : W ≤ C.regularImmersion.U k)
    (b : Fin C.codimension) :
    ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates.residueAtlasEquationFamilyOn C j hj b =
      ∑ d, nativeAtlasEquationMatrix C j k hW hj hk b d *
        ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates.residueAtlasEquationFamilyOn C k hk d :=
  (ArithCoh.Faltings.RiemannRochConstruction.actualConormalEquationMatrix_exists C j k ⟨W,hW⟩ hj hk).choose_spec.1 b

theorem nativeAtlasEquationMatrix_normal (j k : C.regularImmersion.ι) {W : (P).Opens}
    (hW : IsAffineOpen W) (hj : W ≤ C.regularImmersion.U j) (hk : W ≤ C.regularImmersion.U k) :
    resO (le_inf (C.embedding.preimage_mono hj) (C.embedding.preimage_mono hk))
      ((normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)).transition j k) =
      C.embedding.app W (nativeAtlasEquationMatrix C j k hW hj hk).det :=
  (ArithCoh.Faltings.RiemannRochConstruction.actualConormalEquationMatrix_exists C j k ⟨W,hW⟩ hj hk).choose_spec.2

theorem ambientJacobian_equations (j k : C.regularImmersion.ι) (a : Fin (C.dimension+1))
    {W : (P).Opens} (hW : IsAffineOpen W) (hj : W ≤ C.regularImmersion.U j)
    (hk : W ≤ C.regularImmersion.U k) (ha : W ≤ standardOpen (𝓞 K) C.dimension a) (r : Γ(P,W)) :
    C.embedding.app W (ambientJacobian C j a hj ha r) =
      C.embedding.app W ((nativeAtlasEquationMatrix C j k hW hj hk).det * ambientJacobian C k a hk ha r) := by
  letI := ambientAlgebra C W
  have h := jacobianDerivation_matrix C.codimension_add_one (KaehlerDifferential.D (𝓞 K) Γ(P,W))
    (ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates.residueAtlasEquationFamilyOn C j hj)
    (ambientVol C a ha)
    (ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates.residueAtlasEquationFamilyOn C k hk)
    (nativeAtlasEquationMatrix C j k hW hj hk) (nativeAtlasEquationMatrix_spec C j k hW hj hk) r
  change (_ : Γ(P,W)) ∈ Ideal.span (Set.range
    (ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates.residueAtlasEquationFamilyOn C k hk)) at h
  rw [ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates.residueAtlasEquationFamilyOn_ideal C k hW hk] at h
  have h' : C.embedding.app W (ambientJacobian C j a hj ha r -
    (nativeAtlasEquationMatrix C j k hW hj hk).det * ambientJacobian C k a hk ha r) = 0 := h
  rwa [map_sub,sub_eq_zero] at h'
end ArithCoh.Jorgenson.OmegaAdjKaehler
