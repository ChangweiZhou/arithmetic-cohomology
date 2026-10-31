module

public import RequestProject.DRR.InsertionMaps.RowFiltrationTransportCore

/-! Native determinant effect of transporting the middle of an integral exact row. -/

@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.DRR.InsertionMaps
open SerreLambda

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {A B C : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

namespace ExactRow
variable (E : ExactRow R A B C) (θ : B ≃ₗ[R] B)

def transportMiddleSection (s : E.Section) : (E.transportMiddle θ).Section :=
  ⟨θ.toLinearMap ∘ₗ s.1, by
    apply LinearMap.ext
    intro x
    change E.q (θ.symm (θ (s.1 x))) = x
    rw [LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun s.2 x⟩

theorem split_transportMiddle (s : E.Section) :
    (E.transportMiddle θ).split (E.transportMiddleSection θ s) =
      (E.split s).trans θ := by
  apply LinearEquiv.ext
  rintro ⟨a,c⟩
  change θ (E.i a) + θ (s.1 c) = θ (E.i a + s.1 c)
  exact (map_add θ _ _).symm
end ExactRow

theorem genericRowSplit_postcomp (e : (A × C) ≃ₗ[R] B) (θ : B ≃ₗ[R] B) :
    genericRowSplit (K := K) (e.trans θ) =
      (genericRowSplit (K := K) e).trans (baseChangeEquiv (K := K) θ) := by
  have hbc : baseChangeEquiv (K := K) (e.trans θ) =
      (baseChangeEquiv (K := K) e).trans (baseChangeEquiv (K := K) θ) :=
    TensorProduct.AlgebraTensorModule.congr_trans
      (LinearEquiv.refl K K) (LinearEquiv.refl K K) e θ
  unfold genericRowSplit
  rw [hbc]
  apply LinearEquiv.ext
  intro z
  rfl

variable (a : IntegralDeterminantData R K A) (b : IntegralDeterminantData R K B)
  (c : IntegralDeterminantData R K C) (E : ExactRow R A B C) (θ : B ≃ₗ[R] B)

theorem rowScalar_transportMiddle (s : E.Section) (t : (E.transportMiddle θ).Section) :
    rowScalar a b c (E.transportMiddle θ) t =
      determinantScalar b.basis b.basis (baseChangeEquiv (K := K) θ) *
        rowScalar a b c E s := by
  rw [rowScalar_section_independent a b c (E.transportMiddle θ)
    (E.transportMiddleSection θ s) t]
  unfold rowScalar
  rw [ExactRow.split_transportMiddle, genericRowSplit_postcomp,
    determinantScalar_trans _ b.basis]

variable [FaithfulSMul R K]

/-- The defect is forced by the two native row determinant maps. -/
def rowDeterminantTransportDefect (s : E.Section) (t : (E.transportMiddle θ).Section) :
    b.lattice ≃ₗ[R] b.lattice :=
  (rowDeterminantMap a b c E s).symm.trans
    (rowDeterminantMap a b c (E.transportMiddle θ) t)

/-- Its coordinate is the determinant of the actual generic-fibre automorphism;
no scalar, lattice-image equality or unit-one normalization is supplied. -/
theorem rowDeterminantTransportDefect_coordinate
    (s : E.Section) (t : (E.transportMiddle θ).Section) (x : (b.lattice : Submodule R K)) :
    (rowDeterminantTransportDefect a b c E θ s t x : K) =
      determinantScalar b.basis b.basis (baseChangeEquiv (K := K) θ) * (x : K) := by
  let z := (rowDeterminantMap a b c E s).symm x
  have h_old := rowDeterminantMap_coordinate a b c E s z
  change ((rowDeterminantMap a b c E s)
      ((rowDeterminantMap a b c E s).symm x) : K) = _ at h_old
  rw [LinearEquiv.apply_symm_apply] at h_old
  change (rowDeterminantMap a b c (E.transportMiddle θ) t z : K) = _
  rw [rowDeterminantMap_coordinate, rowScalar_transportMiddle a b c E θ s t,
    mul_assoc, ← h_old]

end ArithCoh.DRR.InsertionMaps
