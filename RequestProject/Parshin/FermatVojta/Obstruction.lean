import RequestProject.Parshin.FermatVojta.OrderLattice
import RequestProject.Parshin.FermatVojta.TraceDiscriminant
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.FermatVojta
open scoped BigOperators

/-- Normalization is applied to the actual cardinal of an integral order
quotient, not to a prescribed discriminant exponent. -/
def normalizedOrderDefect (p cardinal : ℕ) : ℝ := (2/(p:ℝ))*Real.log (cardinal:ℝ)
def localRamificationCost (p N q : ℕ) : ℝ := ((p:ℝ)-1)*(N:ℝ)*Real.log (q:ℝ)

theorem twice_triangular (p : ℕ) : 2*(p*(p-1)/2)=p*(p-1) := by
  have h := Finset.sum_range_id_mul_two p
  rw [Finset.sum_range_id] at h
  omega

theorem normalized_index_equality {p q cardinal : ℕ} (hp : 0 < p) (N : ℕ)
    (hcard : cardinal=q^(N*(p*(p-1)/2))) :
    normalizedOrderDefect p cardinal=localRamificationCost p N q := by
  have hpne : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  have ht : 2*((p*(p-1)/2:ℕ):ℝ)=(p:ℝ)*((p:ℝ)-1) := by
    have h := twice_triangular p
    have h' : (2:ℝ)*((p*(p-1)/2:ℕ):ℝ)=(p:ℝ)*((p-1:ℕ):ℝ) := by exact_mod_cast h
    simpa only [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] using h'
  unfold normalizedOrderDefect localRamificationCost
  rw [hcard,Nat.cast_pow,Real.log_pow,Nat.cast_mul]
  field_simp [hpne]
  nlinarith [congrArg (fun t : ℝ => t*(N:ℝ)*Real.log (q:ℝ)) ht]

section ActualOrder
variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [Algebra R S] [Finite (IsLocalRing.ResidueField R)]
  {p : ℕ} (b : Module.Basis (Fin p) R S) (α : S) (a π : R)

/-- Exact finite normalization defect for the actual monogenic order. -/
theorem actual_order_defect (N : ℕ) (hπ : Irreducible π) (hp : 0 < p)
    (hb : ∀ i : Fin p, b i=α^i.val) (hα : α^p=algebraMap R S a) :
    normalizedOrderDefect p
      (Nat.card (S ⧸ (Algebra.adjoin R {algebraMap R S (π^N)*α}).toSubmodule)) =
      localRamificationCost p N (Nat.card (IsLocalRing.ResidueField R)) := by
  have hc := natCard_scaledPowerLattice b hπ N
  rw [scaledPowerLattice_eq_adjoin b α a π N hp hb hα] at hc
  exact normalized_index_equality hp N hc
end ActualOrder

/-- Source normalization of the ramification count in an unramified
extension: e=1, f=p, local residue norm q^p, extension degree p. -/
theorem unramified_ramification_count {p : ℕ} (hp : 0 < p) (N : ℕ) (q : ℝ) :
    ((p:ℝ)-1)*(N:ℝ)*Real.log (q^p)/(p:ℝ)=
      ((p:ℝ)-1)*(N:ℝ)*Real.log q := by
  rw [Real.log_pow]
  field_simp

/-- Once a positive local cost grows linearly, no uniform additive
constant permits a pointwise coefficient below one. -/
theorem no_strict_local_saving {c theta : ℝ} (hc : 0 < c) (htheta : theta < 1)
    (C : ℝ) : ∃ N : ℕ, 1 ≤ N ∧ c*(N:ℝ)>theta*(c*(N:ℝ))+C := by
  have hk : 0 < (1-theta)*c := mul_pos (by linarith) hc
  obtain ⟨N,hN⟩ := exists_nat_gt (max (C/((1-theta)*c)) 1)
  have hC : C < (N:ℝ)*((1-theta)*c) :=
    (div_lt_iff₀ hk).mp ((le_max_left _ _).trans_lt hN)
  have hN1 : (1:ℝ)<(N:ℝ) := (le_max_right _ _).trans_lt hN
  refine ⟨N,by exact_mod_cast (show (1:ℝ) ≤ (N:ℝ) by linarith),?_⟩
  nlinarith

/-- With local finite defect equal to R, any proposed global saving must
come from a correlated metric/other-place correction of exactly this size.
This equivalence does not assert that such a correction exists. -/
theorem required_correlated_cancellation {arithmetic field R metric theta C : ℝ}
    (hidentity : arithmetic-field=R+metric) :
    arithmetic-field ≤ theta*R+C ↔ metric ≤ -(1-theta)*R+C := by
  rw [hidentity]
  constructor <;> intro h <;> nlinarith
end ArithCoh.Parshin.FermatVojta
