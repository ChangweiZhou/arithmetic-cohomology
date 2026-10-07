module
public import RequestProject.Parshin.PrymTriple.Regime
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTriple
open PrymPair
variable {R : Type*} [CommRing R]

/-- The three branch factors contribute r^6 under the inner substitution. -/
theorem inner_branch_product (r z : R) (b : Fin 8 → R) (C : Label) (hC : C∈triples) :
    (∏ i∈C, (r^2*z-r^2*b i))=r^6*∏ i∈C,(z-b i) := by
  have he (i : Fin 8) : r^2*z-r^2*b i=r^2*(z-b i) := by ring
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_const]
  have hc : C.card=3 := (Finset.mem_powersetCard.mp hC).2
  rw [hc,←pow_mul]

theorem inner_cover_equation [IsDomain R] (r z w g : R) (hr : r≠0)
    (b : Fin 8 → R) (C : Label) (hC : C∈triples)
    (h : (r^3*w)^2=(∏ i∈C,(r^2*z-r^2*b i))*g) :
    w^2=(∏ i∈C,(z-b i))*g := by
  rw [inner_branch_product r z b C hC] at h
  have he : r^6*w^2=r^6*((∏ i∈C,(z-b i))*g) := by
    calc _=(r^3*w)^2 := by ring
         _=_ := h
         _=_ := by ring
  exact mul_left_cancel₀ (pow_ne_zero 6 hr) he

theorem outer_normalization_equation [IsDomain R] (x v g : R) (hx : x≠0)
    (h : (x*v)^2=x^3*g) : v^2=x*g := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  calc _=(x*v)^2 := by ring
       _=x^3*g := h
       _=_ := by ring

theorem outside_constant_unit (b : Fin 8 → R) (C : Label) (h : Separated b C) :
    IsUnit (∏ i∈Cᶜ, -(b i)) := by
  apply IsUnit.prod_iff.mpr
  intro i hi
  exact (h.outside_unit i (Finset.mem_compl.mp hi)).neg

def pairSymmetricFrame (u v : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![u^2,u*v,v^2]
def fourSymmetricFrame (u v : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![u^2,v^2,u*v]

theorem pair_symmetric_determinant (u v : R) : (pairSymmetricFrame u v).det=(u*v)^3 := by
  simp [pairSymmetricFrame,Matrix.det_diagonal,Fin.prod_univ_succ]; ring

theorem four_symmetric_determinant (u v : R) : (fourSymmetricFrame u v).det=(u*v)^3 := by
  simp [fourSymmetricFrame,Matrix.det_diagonal,Fin.prod_univ_succ]; ring

/-- The separating source graph is a tree: its only edge carries no harmonic cycle. -/
def separatingIncidence : (Fin 1 → R) →ₗ[R] (Fin 2 → R) where
  toFun x := ![-x 0,x 0]
  map_add' := by intros; ext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; ext i; fin_cases i <;> simp

theorem separating_cycle_kernel : LinearMap.ker (separatingIncidence (R:=R))=⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  intro x y h
  have he := congrFun h 1
  ext i; fin_cases i; exact he

/-- Two covering nodes between the same vertices create a cycle. -/
def coveringIncidence : (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun x := ![-(x 0+x 1),x 0+x 1]
  map_add' := by intros; ext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; ext i; fin_cases i <;> simp <;> ring

def coveringCycleEquiv : R ≃ₗ[R] LinearMap.ker (coveringIncidence (R:=R)) where
  toFun x := ⟨![x,-x],by simp [coveringIncidence]⟩
  invFun x := x.val 0
  map_add' := by intros; apply Subtype.ext; ext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; apply Subtype.ext; ext i; fin_cases i <;> simp
  left_inv := by intro; rfl
  right_inv := by
    intro x
    have he : x.val 0+x.val 1=0 := congrFun x.property 1
    apply Subtype.ext; ext i; fin_cases i
    · rfl
    · simp; linear_combination -he
end ArithCoh.Parshin.PrymTriple
