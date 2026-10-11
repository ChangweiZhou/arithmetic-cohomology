import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-! Rational-function identities for the proposed torsion-incidence obstruction.
These are identities of actual field elements and derivations; relative Jacobians
and principal-divisor identifications are not supplied by this module. -/
namespace ArithCoh.Parshin.AbelJacobiContact

variable {K : Type*} [Field K]

def branchRatio (x a b : K) : K := (x - a) / (x - b)
def rho (x a b : K) : K := (a - b) / ((x - a) * (x - b))

theorem branchRatio_cocycle (x a b c : K) (hb : x - b ≠ 0) :
    branchRatio x a b * branchRatio x b c = branchRatio x a c := by
  unfold branchRatio
  field_simp

theorem rho_difference (x a b : K) (ha : x - a ≠ 0) (hb : x - b ≠ 0) :
    rho x a b = (x - a)⁻¹ - (x - b)⁻¹ := by
  unfold rho
  field_simp
  ring

theorem rho_cocycle (x a b c : K)
    (ha : x - a ≠ 0) (hb : x - b ≠ 0) (hc : x - c ≠ 0) :
    rho x a b + rho x b c = rho x a c := by
  rw [rho_difference x a b ha hb, rho_difference x b c hb hc,
    rho_difference x a c ha hc]
  ring

theorem rho_ratio (x a b c d : K)
    (ha : x - a ≠ 0) (hb : x - b ≠ 0)
    (hc : x - c ≠ 0) (hd : x - d ≠ 0) (hcd : c - d ≠ 0) :
    rho x a b / rho x c d =
      ((a - b) / (c - d)) * ((x - c) * (x - d)) / ((x - a) * (x - b)) := by
  unfold rho
  field_simp

variable {k : Type*} [Field k] [Algebra k K]

/-- The logarithmic derivative is computed by a genuine derivation. -/
theorem logarithmic_derivative (D : Derivation k K K) (x : K) (a b : k)
    (ha : x - algebraMap k K a ≠ 0) (hb : x - algebraMap k K b ≠ 0) :
    D (branchRatio x (algebraMap k K a) (algebraMap k K b)) /
      branchRatio x (algebraMap k K a) (algebraMap k K b) =
      rho x (algebraMap k K a) (algebraMap k K b) * D x := by
  unfold branchRatio rho
  rw [D.leibniz_div]
  simp only [map_sub, D.map_algebraMap, sub_zero, smul_eq_mul]
  field_simp
  ring

end ArithCoh.Parshin.AbelJacobiContact
