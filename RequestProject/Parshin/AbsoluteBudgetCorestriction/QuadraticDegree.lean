import RequestProject.Parshin.AbsoluteBudgetCorestriction.NormParity
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.AdjoinRoot
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Quadratic
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Odd corestricted order rules out a split reconstruction square. -/
theorem nonsquare_of_odd_corestriction (v : AddValuation K (WithTop ℤ))
    (sigma : L) (b : K) (hsigma : sigma ≠ 0)
    (hclass : Corestriction.SameSquareClass (Algebra.norm K sigma) b)
    (hodd : Parity.order v b%2=1) : ¬ IsSquare sigma := by
  rintro ⟨t,ht⟩
  have ht0 : t ≠ 0 := by intro hz; simp [hz] at ht; exact hsigma ht
  have hn : Algebra.norm K t ≠ 0 := Algebra.norm_ne_zero_iff.mpr ht0
  have hsquare : Corestriction.SameSquareClass (Algebra.norm K sigma) (1:K) := by
    refine ⟨Algebra.norm_ne_zero_iff.mpr hsigma,one_ne_zero,Algebra.norm K t,hn,?_⟩
    rw [ht,map_mul,pow_two,one_mul]
  have h₁ := Parity.class_order_parity v _ _ hclass
  have h₂ := Parity.class_order_parity v _ _ hsquare
  have hzero : Parity.order v (1:K)=0 := by simp [Parity.order]
  rw [hzero] at h₂
  omega

def quad (sigma : L) : Polynomial L := Polynomial.X^2-Polynomial.C sigma

theorem irreducible_of_nonsquare (sigma : L) (h : ¬ IsSquare sigma) : Irreducible (quad sigma) := by
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro t ht
  apply h
  exact ⟨t,by simpa only [pow_two] using ht.symm⟩

abbrev Extension (sigma : L) := AdjoinRoot (quad sigma)

theorem quadratic_dimension (sigma : L) : Module.finrank L (Extension sigma)=2 := by
  change Module.finrank L ((Polynomial L) ⧸ Ideal.span {quad sigma})=2
  rw [finrank_quotient_span_eq_natDegree]
  unfold quad
  compute_degree!

/-- The absolute dimension 48 is derived from the 24-dimensional coefficient
field and the quadratic algebra. Nonsquareness makes that algebra a field. -/
theorem absolute_dimension [Algebra ℚ L] [FiniteDimensional ℚ L] (sigma : L)
    (hL : Module.finrank ℚ L=24) : Module.finrank ℚ (Extension sigma)=48 := by
  have h := Module.finrank_mul_finrank ℚ L (Extension sigma)
  rw [hL,quadratic_dimension] at h
  norm_num at h
  exact h.symm
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Quadratic
