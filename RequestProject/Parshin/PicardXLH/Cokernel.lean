import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLH
variable {R : Type*} [CommRing R]

abbrev PetriCoordinates (R : Type*) [CommRing R] := (Fin 4→R)×(Fin 2→R)

def petriMul (s : R) : PetriCoordinates R →ₗ[R] PetriCoordinates R where
  toFun x := (x.1,fun j=>s*x.2 j)
  map_add' := by intro x y;ext <;> simp [mul_add]
  map_smul' := by intro a x;ext <;> simp [mul_assoc,mul_comm,mul_left_comm]

abbrev ResiduePair (s : R) := Fin 2→R ⧸ Ideal.span {s}

def cokernelProjection (s : R) : PetriCoordinates R →ₗ[R] ResiduePair s where
  toFun x := fun j=>Ideal.Quotient.mk (Ideal.span {s}) (x.2 j)
  map_add' := by intro x y;ext j;simp
  map_smul' := by
    intro a x;ext j
    simpa using (Ideal.Quotient.mkₐ R (Ideal.span {s})).toLinearMap.map_smul a (x.2 j)

lemma projection_surjective (s : R) : Function.Surjective (cokernelProjection s) := by
  intro y
  choose a ha using fun j=>Ideal.Quotient.mk_surjective (y j)
  exact ⟨(0,a),funext ha⟩

theorem projection_kernel (s : R) :
    LinearMap.ker (cokernelProjection s)=LinearMap.range (petriMul s) := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro hx
    have hm : ∀ j, x.2 j ∈ Ideal.span {s} := by
      intro j
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact congrFun hx j
    have hdiv : ∀ j, ∃ a : R, a*s=x.2 j := fun j=>Ideal.mem_span_singleton'.mp (hm j)
    choose a ha using hdiv
    refine ⟨(x.1,a),?_⟩
    apply Prod.ext
    · rfl
    · funext j;simpa [petriMul,mul_comm] using ha j
  · rintro ⟨y,rfl⟩
    ext j
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton'.mpr
    exact ⟨y.2 j,by simp [petriMul,mul_comm]⟩

/-- Actual cokernel of the constructed six-coordinate multiplication map.
No isomorphism of geometric Hodge modules is supplied as a conclusion. -/
def petriCokernelEquiv (s : R) :
    (PetriCoordinates R ⧸ LinearMap.range (petriMul s)) ≃ₗ[R] ResiduePair s :=
  (Submodule.quotEquivOfEq _ _ (projection_kernel s).symm).trans
    ((cokernelProjection s).quotKerEquivOfSurjective (projection_surjective s))

end ArithCoh.Parshin.PicardXLH
