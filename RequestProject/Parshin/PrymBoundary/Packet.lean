module
public import RequestProject.Parshin.PrymBoundary.Supports
public import Mathlib.Data.Matrix.ColumnRowPartitioned
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymBoundary
open PrymPair
variable {R : Type*} [CommRing R]

theorem unit_matrix_bijective (M : Matrix (Fin 6) (Fin 6) R) (h : IsUnit M) :
    Function.Bijective M.mulVec := by
  obtain ⟨u,hu⟩ := h
  rw [←hu]
  refine ⟨Matrix.mulVec_injective_of_isUnit u.isUnit,fun w => ⟨(↑u⁻¹ : Matrix (Fin 6) (Fin 6) R).mulVec w,?_⟩⟩
  rw [Matrix.mulVec_mulVec,←Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.one_mulVec]

def fourPacket (a : Fin 8 → R) : Matrix (Fin 6) (Fin 6 ⊕ Fin 6) R :=
  Matrix.fromCols (branchMatrix a) (repairMatrix a)

def packetIdeal (a : Fin 8 → R) : Ideal R :=
  Ideal.span (Set.range (fun s : Fin 6 → Fin 6 ⊕ Fin 6 => ((fourPacket a).submatrix id s).det))

theorem first_minor (a : Fin 8 → R) : (fourPacket a).submatrix id Sum.inl=branchMatrix a := rfl
theorem second_minor (a : Fin 8 → R) : (fourPacket a).submatrix id Sum.inr=repairMatrix a := rfl

theorem four_packet_surjective (a : Fin 8 → R) (K : Edge) (h : UnitAway a K) :
    Function.Surjective (fourPacket a).mulVec := by
  rcases single_collision_alternative a K h with h₁ | h₂
  · intro w
    obtain ⟨v,hv⟩ := (unit_matrix_bijective _ h₁).surjective w
    refine ⟨Sum.elim v 0,?_⟩
    rw [fourPacket,Matrix.fromCols_mulVec_sumElim,hv]
    simp
  · intro w
    obtain ⟨v,hv⟩ := (unit_matrix_bijective _ h₂).surjective w
    refine ⟨Sum.elim 0 v,?_⟩
    rw [fourPacket,Matrix.fromCols_mulVec_sumElim,hv]
    simp

theorem four_packet_fitting_unit (a : Fin 8 → R) (K : Edge) (h : UnitAway a K) :
    packetIdeal a=⊤ := by
  rcases single_collision_alternative a K h with h₁ | h₂
  · apply Ideal.eq_top_of_isUnit_mem (I := packetIdeal a)
      (Ideal.subset_span (Set.mem_range.mpr ⟨Sum.inl,rfl⟩))
    rw [first_minor]
    exact (Matrix.isUnit_iff_isUnit_det _).mp h₁
  · apply Ideal.eq_top_of_isUnit_mem (I := packetIdeal a)
      (Ideal.subset_span (Set.mem_range.mpr ⟨Sum.inr,rfl⟩))
    rw [second_minor]
    exact (Matrix.isUnit_iff_isUnit_det _).mp h₂

/-- Transport from actual stable bases needs only the coordinate formula;
no surjectivity or boundary cotangent assertion is assumed. -/
theorem stable_packet_surjective {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (source : V ≃ₗ[R] (Fin 6 ⊕ Fin 6 → R)) (target : W ≃ₗ[R] (Fin 6 → R))
    (mu : V →ₗ[R] W) (a : Fin 8 → R) (K : Edge) (h : UnitAway a K)
    (hframe : ∀ v, target (mu v)=(fourPacket a).mulVec (source v)) :
    Function.Surjective mu := by
  intro w
  obtain ⟨v,hv⟩ := four_packet_surjective a K h (target w)
  refine ⟨source.symm v,target.injective ?_⟩
  rw [hframe,source.apply_symm_apply,hv]

theorem two_collision_test : ({1,2} : Edge) ∈ edges₁ ∧ ({3,5} : Edge) ∈ edges₂ := by decide
end ArithCoh.Parshin.PrymBoundary
