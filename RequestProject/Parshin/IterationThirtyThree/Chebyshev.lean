import RequestProject.Parshin.IterationThirtyThree.FamilyAlgebra
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyThree
variable {R : Type*} [CommRing R]

def chebPair (t : R) : ℕ → R×R
  | 0 => (1,t)
  | j+1 => ((chebPair t j).2,t*(chebPair t j).2-(chebPair t j).1)
def chebS (t : R) (j : ℕ) := (chebPair t j).1
@[simp] theorem cheb_zero (t : R) : chebS t 0=1 := rfl
@[simp] theorem cheb_one (t : R) : chebS t 1=t := rfl
@[simp] theorem cheb_next (t : R) (j : ℕ) : chebS t (j+1)=(chebPair t j).2 := rfl

theorem cheb_recurrence (t : R) (j : ℕ) :
    chebS t (j+2)=t*chebS t (j+1)-chebS t j := rfl

theorem cheb_cassini (t : R) (j : ℕ) :
    (chebS t j)^2+(chebS t (j+1))^2-t*chebS t j*chebS t (j+1)=1 := by
  induction j with
  | zero => simp [chebPair];ring
  | succ j ih =>
    rw [show j+1+1=j+2 by omega,cheb_recurrence]
    linear_combination ih

def hierarchyN (t : R) (j : ℕ) := 1+chebS t j*chebS t (j+1)

theorem hierarchy_squares (t : R) (j : ℕ) :
    factorP (hierarchyN t j) (t-1)=(chebS t j-chebS t (j+1))^2 ∧
    factorM (hierarchyN t j) (t-1)=(chebS t j+chebS t (j+1))^2 := by
  have h := cheb_cassini t j
  unfold factorP factorM hierarchyN
  constructor <;> linear_combination -h

theorem square_compensation (n b : R) : factorM n b-factorP n b=4*factorH n := by
  unfold factorM factorP factorH
  ring

theorem hierarchy_first (t : R) : hierarchyN t 1=parameterN t := by
  simp [hierarchyN,chebS,chebPair,parameterN]
  ring

theorem cheb_positive_increasing {t : ℤ} (ht : 2≤t) (j : ℕ) :
    0<chebS t j ∧ chebS t j<chebS t (j+1) := by
  induction j with
  | zero => simp [chebPair];omega
  | succ j ih =>
    rw [show j+1+1=j+2 by omega,cheb_recurrence]
    have hb : 0<chebS t (j+1) := lt_trans ih.1 ih.2
    have hx : 0≤(t-2)*chebS t (j+1) := mul_nonneg (by omega) (by omega)
    exact ⟨hb,by nlinarith⟩

theorem cheb_lower_bound {t : ℤ} (ht : 2≤t) (j : ℕ) : t≤chebS t (j+1) := by
  induction j with
  | zero => simp [chebPair]
  | succ j ih =>
    exact ih.trans (le_of_lt (cheb_positive_increasing ht (j+1)).2)

theorem hierarchy_positive {t : ℤ} (ht : 2≤t) {j : ℕ} (hj : 1≤j) :
    0<factorA (hierarchyN t j) (t-1) ∧
    0<factorC (hierarchyN t j) (t-1) ∧
    0<factorH (hierarchyN t j) ∧
    0<factorP (hierarchyN t j) (t-1) ∧
    0<factorM (hierarchyN t j) (t-1) := by
  have ha := (cheb_positive_increasing ht j).1
  have hab := (cheb_positive_increasing ht j).2
  have hb : 0<chebS t (j+1) := lt_trans ha hab
  have hl : t≤chebS t j := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    subst j
    exact cheb_lower_bound ht k
  have hg : t<chebS t j*chebS t (j+1) := by
    have hmul : 0≤(chebS t j-1)*chebS t (j+1) := mul_nonneg (by omega) (by omega)
    nlinarith
  rw [(hierarchy_squares t j).1,(hierarchy_squares t j).2]
  repeat' constructor
  · unfold factorA hierarchyN;nlinarith
  · unfold factorC hierarchyN;nlinarith
  · unfold factorH hierarchyN;exact by nlinarith [mul_pos ha hb]
  · have hz : chebS t j-chebS t (j+1)≠0 := by omega
    exact sq_pos_of_ne_zero hz
  · have hz : chebS t j+chebS t (j+1)≠0 := by omega
    exact sq_pos_of_ne_zero hz

/-- The exceptional high-member equation really is a product of tangent-conic
candidates; ordinary-node classification is not inferred from this identity. -/
theorem third_collision : hierarchyN (-1:ℤ) 3=0 := by norm_num [hierarchyN,chebS,chebPair]

theorem collision_equation (x y z : R) :
    planeEquation 0 (-2) x y z= -((x^2-z^2)^2+y^4) := by
  unfold planeEquation
  ring

theorem collision_factorization {i : R} (hi : i^2= -1) (x y z : R) :
    (x^2-z^2+i*y^2)*(x^2-z^2-i*y^2)=(x^2-z^2)^2+y^4 := by
  linear_combination -(y^4)*hi
end ArithCoh.Parshin.IterationThirtyThree
