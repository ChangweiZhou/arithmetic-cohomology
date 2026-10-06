module
public import RequestProject.Parshin.PrymBoundary.Fixed
public import RequestProject.Parshin.PrymBoundary.AnchorFixed
public import RequestProject.Parshin.PrymBoundary.Packet
public import RequestProject.Parshin.PrymBoundary.Census
public import RequestProject.Parshin.PrymBoundary.Vanishing
public import RequestProject.Parshin.PrymBoundary.Realization
public import RequestProject.Parshin.PrymBoundary.Specialization
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymBoundary
open PrymPair
variable {R : Type*} [CommRing R]

/-- The stable basis realization identifies matrices. It does not assume
anything about the stable image, cokernel or its length. -/
theorem stable_range_coordinates {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (source : V ≃ₗ[R] Six R) (target : W ≃ₗ[R] Six R)
    (mu : V →ₗ[R] W) (M : Matrix (Fin 6) (Fin 6) R)
    (hframe : ∀ v, target (mu v)=M.mulVec (source v)) :
    (LinearMap.range mu).map target.toLinearMap=LinearMap.range M.mulVecLin := by
  have he : target.toLinearMap.comp mu=M.mulVecLin.comp source.toLinearMap := by
    apply LinearMap.ext
    intro v
    exact hframe v
  rw [←LinearMap.range_comp,he,LinearMap.range_comp_of_range_eq_top _ source.range]

def stableFixedCokernelEquiv {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (source : V ≃ₗ[R] Six R) (target : W ≃ₗ[R] Six R)
    (mu : V →ₗ[R] W) (a : Fin 8 → R) (h : UnitAway a {1,2})
    (hframe : ∀ v, target (mu v)=(branchMatrix a).mulVec (source v)) :
    (W ⧸ LinearMap.range mu) ≃ₗ[R] R ⧸ Ideal.span {a 1-a 2} :=
  (Submodule.Quotient.equiv _ _ target (stable_range_coordinates source target mu _ hframe)).trans
    (fixedCokernelEquiv a h)

theorem stable_fixed_length {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [IsDomain R] [IsDiscreteValuationRing R]
    (source : V ≃ₗ[R] Six R) (target : W ≃ₗ[R] Six R)
    (mu : V →ₗ[R] W) (a : Fin 8 → R) (h : UnitAway a {1,2})
    (ht : a 1-a 2 ≠ 0)
    (hframe : ∀ v, target (mu v)=(branchMatrix a).mulVec (source v)) :
    Module.length R (W ⧸ LinearMap.range mu)=IsDiscreteValuationRing.addVal R (a 1-a 2) := by
  rw [(stableFixedCokernelEquiv source target mu a h hframe).length_eq,quotient_length _ ht]

theorem stable_repair_isomorphism {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (source : V ≃ₗ[R] Six R) (target : W ≃ₗ[R] Six R)
    (mu : V →ₗ[R] W) (a : Fin 8 → R) (h : UnitAway a {1,2})
    (hframe : ∀ v, target (mu v)=(repairMatrix a).mulVec (source v)) :
    Function.Bijective mu := by
  have hb := unit_matrix_bijective _ (repair_at_original_collision a h)
  constructor
  · intro v w he
    apply source.injective
    apply hb.injective
    rw [←hframe,←hframe,he]
  · intro w
    obtain ⟨v,hv⟩ := hb.surjective (target w)
    refine ⟨source.symm v,target.injective ?_⟩
    rw [hframe,source.apply_symm_apply,hv]

theorem repair_supplies_node (a : Fin 8 → R) (h : UnitAway a {1,2}) :
    IsUnit (evaluate (a 2) (extended (quartic (a 5) (rootsCubic (a 0) (a 6) (a 7))))) := by
  rw [quartic_evaluation,cubic_factors]
  simpa only [mul_assoc] using (((h 2 5 (by decide) (by decide)).mul (h 2 0 (by decide) (by decide))).mul
    (h 2 6 (by decide) (by decide))).mul (h 2 7 (by decide) (by decide))

/-- Combine the intrinsic length with the doubled source node thickness. -/
theorem defect_half_thickness [IsDomain R] [IsDiscreteValuationRing R]
    (a : Fin 8 → R) (h : UnitAway a {1,2}) (ht : a 1-a 2 ≠ 0)
    (s : R) (hs : IsUnit s) :
    2*Module.length R (Six R ⧸ LinearMap.range (branchMatrix a).mulVecLin)=
      IsDiscreteValuationRing.addVal R (-((a 1-a 2)^2*s^2)) := by
  rw [fixed_cokernel_length a h ht,node_thickness _ _ hs]

theorem determinant_regressions (t : R) :
    (branchMatrix (![2,t,0,3,5,7,11,13] : Fin 8 → R)).det= -495*t*(t-5)*(t-3)*(t-2) ∧
    (repairMatrix (![2,t,0,3,5,7,11,13] : Fin 8 → R)).det=16016*(t-7) := by
  rw [seven_factor_determinant,repair_determinant]
  simp [branchDet]
  constructor <;> ring
end ArithCoh.Parshin.PrymBoundary
