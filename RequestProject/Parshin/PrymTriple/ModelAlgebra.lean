module
public import RequestProject.Parshin.PrymUniversal
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTriple
variable {R : Type*} [CommRing R]

/-- Component coordinates: two elliptic, five genus-two, with the double-pole
coefficient matched across the separating node. -/
def matching : (Fin 7 → R) →ₗ[R] R where
  toFun v := v 1-v 2
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

def glued := LinearMap.ker (matching (R:=R))

def glue : (Fin 6 → R) →ₗ[R] glued (R:=R) where
  toFun s := ⟨![s 0,s 1,s 1,s 2,s 3,s 4,s 5],by simp [glued,matching]⟩
  map_add' := by intros; apply Subtype.ext; ext i; fin_cases i <;> rfl
  map_smul' := by intros; apply Subtype.ext; ext i; fin_cases i <;> rfl

/-- The component restriction calculation proves both independence and spanning. -/
def gluingEquiv : (Fin 6 → R) ≃ₗ[R] glued (R:=R) where
  __ := glue
  invFun v := ![v.val 0,v.val 1,v.val 3,v.val 4,v.val 5,v.val 6]
  left_inv := by intro v; ext i; fin_cases i <;> rfl
  right_inv := by
    intro v
    have hv : v.val 1=v.val 2 := sub_eq_zero.mp v.property
    apply Subtype.ext; ext i; fin_cases i <;> simp [glue,hv]

/-- Standard base change supplies the comparison isomorphism. The input is
its individual component restrictions, not independence or a determinant. -/
theorem unit_basis_from_component_restrictions [IsLocalRing R]
    (A : Matrix (Fin 6) (Fin 6) R)
    (comparison : (Fin 6 → IsLocalRing.ResidueField R) ≃ₗ[IsLocalRing.ResidueField R]
      glued (R:=IsLocalRing.ResidueField R))
    (h : ∀ j, comparison (((A.map (IsLocalRing.residue R)).col j))=
      glue (Pi.single j 1)) : IsUnit A.det := by
  let B := A.map (IsLocalRing.residue R)
  have he : comparison.toLinearMap.comp B.mulVecLin=glue := by
    apply (Pi.basisFun (IsLocalRing.ResidueField R) (Fin 6)).ext
    intro j
    simpa [B,LinearMap.comp_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
      using h j
  have hs : Function.Surjective B.mulVec := by
    intro y
    let x := (gluingEquiv (R:=IsLocalRing.ResidueField R)).symm (comparison y)
    refine ⟨x,comparison.injective ?_⟩
    have hx := LinearMap.congr_fun he x
    change comparison (B.mulVec x)=comparison y
    exact hx.trans ((gluingEquiv (R:=IsLocalRing.ResidueField R)).apply_symm_apply _)
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [RingHom.map_det]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det B).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp hs))

/-- A unit H makes all six coefficients integral in the nodal dualizing frame. -/
def bicanonicalNode (U V : R) (H : Rˣ) : Fin 6 → R :=
  ![4*U^2*(↑H⁻¹)^2,4*(↑H⁻¹)^2,4*V^2*(↑H⁻¹)^2,
    4*V^4*(↑H⁻¹)^2,4*V^6*(↑H⁻¹)^2,4*V*↑H⁻¹]

def canonicalNode (U V : R) (H : Rˣ) : Fin 3 → R :=
  ![2*U*↑H⁻¹,2*V*↑H⁻¹,2*V^3*↑H⁻¹]

theorem node_leading_unit (H : Rˣ) (h2 : IsUnit (2:R)) :
    IsUnit ((4:R)*(↑H⁻¹:R)^2) ∧ IsUnit ((2:R)*(↑H⁻¹:R)) := by
  constructor
  · rw [show (4:R)=(2:R)^2 by ring]
    exact (h2.pow 2).mul ((H⁻¹).isUnit.pow 2)
  · exact h2.mul (H⁻¹).isUnit

theorem bicanonical_node_identity (U V : R) (H : Rˣ) :
    (V^2*(H:R)^2) • bicanonicalNode U V H=
      (4:R) • ![(U*V)^2,V^2,V^4,V^6,V^8,V^3*(H:R)] := by
  have hh : (H:R)*(↑H⁻¹:R)=1 := H.mul_inv
  have hh2 : (H:R)^2*(↑H⁻¹:R)^2=1 := by rw [←mul_pow,hh]; simp
  ext i; fin_cases i <;> norm_num [bicanonicalNode,Pi.smul_apply,smul_eq_mul]
  · linear_combination 4*U^2*V^2*hh2
  · linear_combination 4*V^2*hh2
  · linear_combination 4*V^4*hh2
  · linear_combination 4*V^6*hh2
  · linear_combination 4*V^8*hh2
  · linear_combination 4*V^3*(H:R)*hh

theorem canonical_node_identity (U V : R) (H : Rˣ) :
    (V*(H:R)) • canonicalNode U V H=
      (2:R) • ![U*V,V^2,V^4] := by
  have hh : (H:R)*(↑H⁻¹:R)=1 := H.mul_inv
  ext i; fin_cases i <;> norm_num [canonicalNode,Pi.smul_apply,smul_eq_mul]
  · linear_combination 2*U*V*hh
  · linear_combination 2*V^2*hh
  · linear_combination 2*V^4*hh

theorem covering_node_identity (U V : R) : V^2*U^2=(U*V)^2 := by ring

theorem elliptic_collision_thickness [IsDomain R] [IsDiscreteValuationRing R]
    (r d : R) (hd : IsUnit d) :
    IsDiscreteValuationRing.addVal R ((r^2*d)^2)=
      4*IsDiscreteValuationRing.addVal R r := by
  simp [IsDiscreteValuationRing.addVal_pow,IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hd]
  ring

/-- Saturation in the ambient free module. A nonzero determinant clears
all denominators; saturating a full-rank image therefore erases its defect. -/
def saturated {n : ℕ} (L : Submodule R (Fin n → R)) (x : Fin n → R) : Prop :=
  ∃ a : R, a≠0 ∧ a • x∈L

theorem full_rank_saturation {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (hA : A.det≠0)
    (x : Fin n → R) : saturated (LinearMap.range A.mulVecLin) x := by
  refine ⟨A.det,hA,?_⟩
  refine ⟨A.adjugate.mulVec x,?_⟩
  simp [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,Matrix.mul_adjugate,
    Matrix.smul_mulVec]
theorem full_rank_minor_saturation {n m : ℕ} (M : Matrix (Fin n) (Fin m) R)
    (s : Fin n → Fin m) (h : (M.submatrix id s).det≠0) (x : Fin n → R) :
    saturated (LinearMap.range M.mulVecLin) x := by
  obtain ⟨a,ha,hx⟩ := full_rank_saturation (M.submatrix id s) h x
  have he : LinearMap.range (M.submatrix id s).mulVecLin≤LinearMap.range M.mulVecLin := by
    rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨s j,rfl⟩
  exact ⟨a,ha,he hx⟩

end ArithCoh.Parshin.PrymTriple
