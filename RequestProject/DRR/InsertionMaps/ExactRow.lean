module

public import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransport
public import RequestProject.DRR.InsertionMaps.ExactRowDeterminantCore
public import RequestProject.DRR.InsertionMaps.ExactRowQuotientCore
public import RequestProject.DRR.InsertionMaps.ExactRowSplitCore

/-!
# Actual determinant maps of integral short exact rows

The maps are constructed from the injection, quotient and an integral section.
Projectivity of the quotient produces that section. Its change is an upper
shear, so the determinant map is independent of the section. All lattice
equalities precede passage to Picard classes.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.DRR.InsertionMaps

open SerreLambda

section Rows

variable {R : Type*} [CommRing R]
  {A B C : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

namespace ExactRow

variable (E : ExactRow R A B C)

@[simp] theorem split_apply (s : E.Section) (a : A) (c : C) :
    E.split s (a, c) = E.i a + s.1 c := rfl

@[simp] theorem quotient_split (s : E.Section) (z : A × C) :
    E.q (E.split s z) = z.2 := by
  change E.q (E.i z.1 + s.1 z.2) = z.2
  rw [map_add, E.exact.apply_apply_eq_zero, zero_add]
  exact LinearMap.congr_fun s.2 z.2

@[simp] theorem split_symm_snd (s : E.Section) (b : B) :
    ((E.split s).symm b).2 = E.q b := by
  rw [← E.quotient_split s, LinearEquiv.apply_symm_apply]

end ExactRow
end Rows

section Generic

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {A B C : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

@[simp] theorem genericRowSplit_tmul (e : (A × C) ≃ₗ[R] B)
    (k : K) (a : A) (c : C) :
    genericRowSplit (K := K) e (k ⊗ₜ[R] a, k ⊗ₜ[R] c) = k ⊗ₜ[R] e (a,c) := by
  simp [genericRowSplit, baseChangeEquiv]

variable (a : IntegralDeterminantData R K A) (b : IntegralDeterminantData R K B)
  (c : IntegralDeterminantData R K C) (E : ExactRow R A B C)

variable [FaithfulSMul R K]

@[simp] theorem rowDeterminantMap_coordinate (s : E.Section)
    (x : a.lattice ⊗[R] c.lattice) :
    (rowDeterminantMap a b c E s x : K) =
      rowScalar a b c E s * (Submodule.tensorEquivMul a.lattice c.lattice x : K) := rfl

end Generic
end ArithCoh.DRR.InsertionMaps
