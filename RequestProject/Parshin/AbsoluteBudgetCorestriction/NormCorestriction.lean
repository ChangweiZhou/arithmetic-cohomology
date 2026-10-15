import RequestProject.Parshin.AbsoluteBudgetCorestriction.SquareWitness
import Mathlib.RingTheory.Norm.Basic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Corestriction
/-- Equality of genuine nonzero square classes, with an explicit witness.
No inclusion of the norm quadratic field into the reconstruction field is asserted. -/
def SameSquareClass {K : Type*} [Field K] (a b : K) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ ∃ t : K, t ≠ 0 ∧ a=b*t^2

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

theorem norm_square_transfer (sigma F R Z U : L)
    (hZ : Z ≠ 0) (hU : U ≠ 0)
    (hsigma : sigma=R*Z^2) (hF : F=R*U^2) :
    Algebra.norm K sigma=Algebra.norm K F*(Algebra.norm K Z/Algebra.norm K U)^2 := by
  have hNU : Algebra.norm K U ≠ 0 := Algebra.norm_ne_zero_iff.mpr hU
  rw [hsigma,hF,map_mul,map_mul,map_pow,map_pow]
  field_simp <;> ring

theorem norm_preserves_square_class (a b : L) (h : SameSquareClass a b) :
    SameSquareClass (Algebra.norm K a) (Algebra.norm K b) := by
  obtain ⟨ha,hb,t,ht,he⟩ := h
  refine ⟨Algebra.norm_ne_zero_iff.mpr ha,Algebra.norm_ne_zero_iff.mpr hb,
    Algebra.norm K t,Algebra.norm_ne_zero_iff.mpr ht,?_⟩
  rw [he,map_mul,map_pow]

/-- The norm of the reconstruction scalar is obtained from the norm of F,
not from a presumed subfield of the reconstruction extension. -/
theorem corestricted_square_witness [CharZero K]
    (sigma F R Z U : L) (k v u : K)
    (hZ : Z ≠ 0) (hU : U ≠ 0) (hu : u ≠ 0)
    (hsigma : sigma=R*Z^2) (hF : F=R*U^2)
    (hk : k=v/u) (hc : k^4-432 ≠ 0)
    (hnorm : Algebra.norm K F=Squares.normExpression k) :
    Algebra.norm K sigma=
      (-(v^4-432*u^4)*Squares.Bhom v u)*
        (Squares.S k/u^11*(Algebra.norm K Z/Algebra.norm K U))^2 := by
  rw [norm_square_transfer sigma F R Z U hZ hU hsigma hF,hnorm,
    Squares.norm_square_witness k hc]
  have hs := Squares.homogeneous_square_witness v u hu
  rw [← hk] at hs
  rw [hs]
  ring

theorem actual_norm_class [CharZero K]
    (sigma F R Z U : L) (k v u : K)
    (hSigma : sigma ≠ 0) (hZ : Z ≠ 0) (hU : U ≠ 0) (hu : u ≠ 0) (hk0 : k ≠ 0)
    (hsigma : sigma=R*Z^2) (hF : F=R*U^2) (hk : k=v/u)
    (hc : k^4-432 ≠ 0) (hnorm : Algebra.norm K F=Squares.normExpression k) :
    SameSquareClass (Algebra.norm K sigma) (-(v^4-432*u^4)*Squares.Bhom v u) := by
  have hn : Algebra.norm K sigma ≠ 0 := Algebra.norm_ne_zero_iff.mpr hSigma
  have he := corestricted_square_witness sigma F R Z U k v u hZ hU hu hsigma hF hk hc hnorm
  have hS : Squares.S k ≠ 0 := by unfold Squares.S; exact div_ne_zero (pow_ne_zero _ hk0) (by aesop)
  have hw : Squares.S k/u^11*(Algebra.norm K Z/Algebra.norm K U) ≠ 0 :=
    mul_ne_zero (div_ne_zero hS (pow_ne_zero _ hu))
      (div_ne_zero (Algebra.norm_ne_zero_iff.mpr hZ) (Algebra.norm_ne_zero_iff.mpr hU))
  refine ⟨hn,?_,_,hw,he⟩
  intro hz
  rw [hz,zero_mul] at he
  exact hn he
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Corestriction
