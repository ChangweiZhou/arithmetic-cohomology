import RequestProject.Parshin.IterationThirtyThree.Chebyshev
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyFour
open ArithCoh.Parshin.IterationThirtyThree
variable {R : Type*} [CommRing R]

def reciprocalPair (s : R) : ℕ → R×R
  | 0 => (1,1)
  | j+1 => ((reciprocalPair s j).2,(reciprocalPair s j).2-s^2*(reciprocalPair s j).1)
def reciprocalS (s : R) (j : ℕ) := (reciprocalPair s j).1
@[simp] theorem reciprocal_zero (s : R) : reciprocalS s 0=1 := rfl
@[simp] theorem reciprocal_one (s : R) : reciprocalS s 1=1 := rfl
@[simp] theorem reciprocal_next (s : R) (j : ℕ) :
    reciprocalS s (j+1)=(reciprocalPair s j).2 := rfl

theorem reciprocal_recurrence (s : R) (j : ℕ) :
    reciprocalS s (j+2)=reciprocalS s (j+1)-s^2*reciprocalS s j := rfl

theorem reciprocal_constant (j : ℕ) : reciprocalS (0:R) j=1 := by
  have h : reciprocalS (0:R) j=1 ∧ reciprocalS (0:R) (j+1)=1 := by
    induction j with
    | zero => simp [reciprocalPair]
    | succ j ih =>
      rw [show j+1+1=j+2 by omega,reciprocal_recurrence,ih.1,ih.2]
      simp
  exact h.1

/-- Genuine reciprocal-polynomial producer for every Chebyshev index. -/
theorem reciprocal_cheb {K : Type*} [Field K] (s : K) (hs : s≠0) (j : ℕ) :
    reciprocalS s j=s^j*chebS (1/s) j := by
  have h : reciprocalS s j=s^j*chebS (1/s) j ∧
      reciprocalS s (j+1)=s^(j+1)*chebS (1/s) (j+1) := by
    induction j with
    | zero => simp [reciprocalPair,chebPair,hs]
    | succ j ih =>
      refine ⟨ih.2,?_⟩
      rw [show j+1+1=j+2 by omega,reciprocal_recurrence,cheb_recurrence,ih.1,ih.2]
      simp only [pow_succ]
      field_simp
  exact h.1

def reciprocalN (s : R) (j : ℕ) := s^(2*j+1)+reciprocalS s j*reciprocalS s (j+1)

theorem reciprocalN_constant (j : ℕ) : reciprocalN (0:R) j=1 := by
  unfold reciprocalN
  rw [reciprocal_constant j,reciprocal_constant (j+1)]
  simp

theorem reciprocal_hierarchy {K : Type*} [Field K] (s : K) (hs : s≠0) (j : ℕ) :
    reciprocalN s j=s^(2*j+1)*hierarchyN (1/s) j := by
  unfold reciprocalN hierarchyN
  rw [reciprocal_cheb s hs j,reciprocal_cheb s hs (j+1)]
  have he : s^j*s^(j+1)=s^(2*j+1) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    _=s^(2*j+1)+(s^j*s^(j+1))*(chebS (1/s) j*chebS (1/s) (j+1)) := by ring
    _=_ := by rw [he];ring

theorem reciprocal_first (s : R) : reciprocalN s 1=1-s^2+s^3 := by
  simp [reciprocalN,reciprocalS,reciprocalPair]
  ring
end ArithCoh.Parshin.IterationThirtyFour
