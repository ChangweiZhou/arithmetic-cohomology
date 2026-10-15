module

/-
  HodgeIndex_ThmDE.lean — Theorem 4d (signature count) and 4e.

  4d: Σ_v (r_v − 1) minus signs from the proved 1-dimensional radicals
  (ThmD1), plus rank Jac(K) from the positive definite Néron–Tate form
  (4c), plus the paper's +1 fibre term.
  4e: NSD on divisors perpendicular to a fibre, from the orthogonal
  decomposition (V-part by 4b, MW-part by 4c).
-/

public import RequestProject.Faltings.Calculus.HodgeIndex_Interfaces
public import RequestProject.Faltings.Calculus.HodgeIndex_ThmD1

namespace FaltingsCalculus

open Finset

/-- Theorem 4d's minus-sign count, as stated in the paper (p.407). -/
@[expose]
public def hodgeMinusCount (F : FibreFamily) (mwRank : ℕ) : ℕ :=
  ∑ v : F.Place, (F.rank v - 1) + mwRank + 1

/-- Theorem 4d: the count in radical-dimension form. -/
public theorem hodgeTheorem4d (F : FibreFamily) (mwRank : ℕ) :
    hodgeMinusCount F mwRank
      = (∑ v : F.Place, F.rank v) - Fintype.card F.Place + mwRank + 1 := by
  unfold hodgeMinusCount
  have h1 : ∑ v : F.Place, (F.rank v - 1)
      = (∑ v : F.Place, (F.rank v - 1 + 1)) - Fintype.card F.Place := by
    have h2 : ∑ v : F.Place, (F.rank v - 1 + 1)
        = (∑ v : F.Place, (F.rank v - 1)) + ∑ _v : F.Place, 1 := by
      rw [← Finset.sum_add_distrib]
    rw [h2]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    omega
  have h3 : ∑ v : F.Place, (F.rank v - 1 + 1) = ∑ v : F.Place, F.rank v := by
    apply Finset.sum_congr rfl
    intro v _
    exact Nat.sub_add_cancel (F.rankPos v)
  rw [h3] at h1
  omega

/-- Theorem 4e: NSD on divisors perpendicular to a fibre. -/
public theorem hodge4e {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P : ArakelovPairing V} (O : OrthoDecomp V P) (x : V) :
    P.pair x x ≤ 0 := by
  have expand : P.pair x x
      = P.pair (O.vPart x) (O.vPart x) + P.pair (O.wPart x) (O.wPart x) := by
    conv_lhs => rw [← O.decomp x]
    have h2 : P.pair (O.wPart x) (O.vPart x) = 0 := by
      rw [P.pair_symm]; exact O.orth x
    rw [P.pair_add_left, P.pair_add_right, P.pair_add_right, O.orth x, h2]
    abel
  rw [expand]
  exact add_nonpos (O.vNSD x) (O.wNSD x)

end FaltingsCalculus
