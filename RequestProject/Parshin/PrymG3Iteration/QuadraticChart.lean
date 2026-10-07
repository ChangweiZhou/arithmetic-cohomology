import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymG3Iteration

section Chart
variable {A : Type*} [CommRing A] (t : A)
abbrev NodeAlgebra := QuadraticAlgebra A t 0

def nodeParameter : NodeAlgebra t := QuadraticAlgebra.omega

theorem nodeParameter_square : nodeParameter t ^ 2 = algebraMap A (NodeAlgebra t) t := by
  ext <;> simp [nodeParameter,pow_two]

theorem node_ghost_parameter : star (nodeParameter t) = -nodeParameter t := by
  ext <;> simp [nodeParameter]

variable [Invertible (2:A)]

theorem two_regular (x : A) (h : x = -x) : x = 0 := by
  apply (isUnit_of_invertible (2:A)).mul_left_injective
  have hh : (2:A)*x = 0 := by linear_combination h
  simpa only [mul_comm,mul_zero,zero_mul] using hh

theorem node_fixed_iff (x : NodeAlgebra t) : star x = x ↔ x.im = 0 := by
  constructor
  · intro h
    have hh := congrArg QuadraticAlgebra.im h
    exact two_regular x.im (by simpa only [mul_comm,mul_zero,zero_mul] using hh.symm)
  · intro h
    apply QuadraticAlgebra.ext <;> simp [h]

theorem node_signed_fixed_iff (x : NodeAlgebra t) : -star x = x ↔ x.re = 0 := by
  constructor
  · intro h
    have hh := congrArg QuadraticAlgebra.re h
    exact two_regular x.re (by simpa only [QuadraticAlgebra.re_neg,QuadraticAlgebra.re_star,zero_mul,add_zero] using hh.symm)
  · intro h
    apply QuadraticAlgebra.ext <;> simp [h]

/-- Actual semilinear ghost on a character-framed source. Its rank census
is supplied by the separate transvection representation calculation. -/
def chartGhost {p n : ℕ} :
    ((Fin p → NodeAlgebra t) × (Fin n → NodeAlgebra t)) →ₗ[A]
      ((Fin p → NodeAlgebra t) × (Fin n → NodeAlgebra t)) where
  toFun x := (fun i => star (x.1 i),fun j => -star (x.2 j))
  map_add' x y := by ext i <;> simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,star_add,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg,zero_mul,add_zero,neg_add]
  map_smul' r x := by ext i <;> simp

def chartInvariants (p n : ℕ) := LinearMap.ker (chartGhost (p:=p) (n:=n) t-LinearMap.id)

theorem chart_invariant_coordinates {p n : ℕ}
    (x : (Fin p → NodeAlgebra t) × (Fin n → NodeAlgebra t)) :
    x ∈ chartInvariants t p n ↔
      (∀ i, (x.1 i).im = 0) ∧ (∀ j, (x.2 j).re = 0) := by
  change (chartGhost t x-x = 0) ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    constructor
    · intro i
      apply (node_fixed_iff t _).mp
      exact congrArg (fun y => y.1 i) h
    · intro j
      apply (node_signed_fixed_iff t _).mp
      exact congrArg (fun y => y.2 j) h
  · rintro ⟨hp,hn⟩
    apply Prod.ext
    · funext i; exact (node_fixed_iff t _).mpr (hp i)
    · funext j; exact (node_signed_fixed_iff t _).mpr (hn j)

/-- All invariants, with no missing saturation or assumed determinant order. -/
def invariantCoordinates (p n : ℕ) :
    ((Fin p → A) × (Fin n → A)) ≃ₗ[A] chartInvariants t p n where
  toFun x := ⟨(fun i => ⟨x.1 i,0⟩,fun j => ⟨0,x.2 j⟩), by
    apply (chart_invariant_coordinates t _).mpr
    simp⟩
  invFun x := (fun i => (x.val.1 i).re,fun j => (x.val.2 j).im)
  left_inv x := rfl
  right_inv x := by
    apply Subtype.ext
    obtain ⟨hp,hn⟩ := (chart_invariant_coordinates t x.val).mp x.property
    apply Prod.ext
    · funext i; apply QuadraticAlgebra.ext <;> simp [hp i]
    · funext j; apply QuadraticAlgebra.ext <;> simp [hn j]
  map_add' x y := by apply Subtype.ext; ext i <;> simp
  map_smul' r x := by apply Subtype.ext; ext i <;> simp

/-- The columns of the actual invariant inclusion: plus constants and z times
minus constants. This precedes scalar extension of the invariant basis. -/
theorem invariantCoordinates_minus_generator {p n : ℕ}
    (x : (Fin p → A) × (Fin n → A)) (j : Fin n) :
    ((invariantCoordinates t p n x).val.2 j) =
      nodeParameter t * algebraMap A (NodeAlgebra t) (x.2 j) := by
  ext <;> simp [invariantCoordinates,nodeParameter]

/-- Matrix of the B-linear extension of the actual invariant generators. -/
def adjunctionMatrix (p n : ℕ) : Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) (NodeAlgebra t) :=
  Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => nodeParameter t))

/-- The actual B-linear extension in the invariant coordinate basis. -/
def coordinateAdjunction (p n : ℕ) :
    ((Fin p ⊕ Fin n) → NodeAlgebra t) →ₗ[NodeAlgebra t]
      ((Fin p ⊕ Fin n) → NodeAlgebra t) :=
  (adjunctionMatrix t p n).mulVecLin

/-- On the original A-module this extension agrees with the invariant inclusion.
Thus its determinant is attached to the classified lattice, not an unrelated
chosen diagonal matrix. -/
theorem coordinateAdjunction_invariant_inclusion (p n : ℕ)
    (x : (Fin p → A) × (Fin n → A)) :
    coordinateAdjunction t p n
      (Sum.elim (fun i => algebraMap A (NodeAlgebra t) (x.1 i))
        (fun j => algebraMap A (NodeAlgebra t) (x.2 j))) =
      Sum.elim (fun i => (invariantCoordinates t p n x).val.1 i)
        (fun j => (invariantCoordinates t p n x).val.2 j) := by
  funext i
  cases i with
  | inl i =>
    simp only [coordinateAdjunction,adjunctionMatrix,Matrix.mulVecLin_apply,
      Matrix.mulVec_diagonal,Sum.elim_inl,one_mul]
    ext <;> simp [invariantCoordinates]
  | inr j =>
    simp only [coordinateAdjunction,adjunctionMatrix,Matrix.mulVecLin_apply,
      Matrix.mulVec_diagonal,Sum.elim_inr]
    exact (invariantCoordinates_minus_generator t x j).symm

omit [Invertible (2:A)] in
theorem adjunction_determinant (p n : ℕ) :
    (adjunctionMatrix t p n).det = nodeParameter t ^ n := by
  simp [adjunctionMatrix,Matrix.det_diagonal,Fintype.prod_sum_type]

omit [Invertible (2:A)] in
theorem genus_three_adjunction_determinant :
    (adjunctionMatrix t 141 48).det = algebraMap A (NodeAlgebra t) (t^24) := by
  rw [adjunction_determinant,show 48 = 2*24 by decide, pow_mul,nodeParameter_square,map_pow]

end Chart
end ArithCoh.Parshin.PrymG3Iteration
