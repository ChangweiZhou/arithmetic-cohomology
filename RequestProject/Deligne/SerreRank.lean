import RequestProject.Deligne.SerreData
import RequestProject.Deligne.QIsoCohomology

/-!
# Rank form of two-chart Serre duality over a field (A06)

Over a field `k`, for Serre duality data `D : SerreData k` (two-chart Čech complexes `C(L)`,
`C(L')`, `L' = ω ⊗ L⁻¹`, with the residue-pairing quasi-isomorphism `C(L') → P^∨[−1]`,
`D.duality`):
* `finrank_ker_dualD`, `finrank_coker_dualD`: `dim ker(−d^∨) = dim coker d`,
  `dim coker(−d^∨) = dim ker d` for a map of finite-dimensional spaces;
* **`SerreData.finrank_h0_dual_eq_h1`**: `h⁰(L') = h¹(L)`;
* **`SerreData.finrank_h1_dual_eq_h0`**: `h¹(L') = h⁰(L)`.
The proofs take `H⁰`/`H¹` of the quasi-isomorphisms `D.duality` and `D.model`
(`IsQIso.cohH0Equiv`, `IsQIso.cohH1Equiv`) and dualize over `k`.
-/

noncomputable section
open Module
namespace ArithCoh.Deligne
universe u

section Field
variable {k : Type*} [Field k] {P0 P1 : Type*} [AddCommGroup P0] [Module k P0]
  [AddCommGroup P1] [Module k P1] (d : P0 →ₗ[k] P1)

/-- `dim ker(−d^∨) = dim coker d`. -/
theorem finrank_ker_dualD [FiniteDimensional k P1] :
    finrank k (LinearMap.ker (dualD d)) = finrank k (P1 ⧸ LinearMap.range d) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (d.dualMap)
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range d)
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at h1
  have hk : LinearMap.ker (dualD d) = LinearMap.ker d.dualMap := by
    ext x; simp [dualD]
  rw [hk]
  omega

/-- `dim coker(−d^∨) = dim ker d`. -/
theorem finrank_coker_dualD [FiniteDimensional k P0] [FiniteDimensional k P1] :
    finrank k (Module.Dual k P0 ⧸ LinearMap.range (dualD d)) = finrank k (LinearMap.ker d) := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range (d.dualMap))
  have h2 := LinearMap.finrank_range_add_finrank_ker d
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at h1
  rw [dualD, LinearMap.range_neg]
  omega

end Field

namespace SerreData
variable {k : Type u} [Field k] (D : SerreData k)

/-- **Rank Serre duality, `h⁰(L') = h¹(L)`**, from `D.duality` over a field. -/
theorem finrank_h0_dual_eq_h1 :
    finrank k (LinearMap.ker (cech2 D.s0 D.s1)) =
      finrank k (D.M01 ⧸ LinearMap.range (cech2 D.r0 D.r1)) :=
  D.duality.cohH0Equiv.finrank_eq.trans ((finrank_ker_dualD D.dP).trans
    D.model.cohH1Equiv.finrank_eq)

/-- **Rank Serre duality, `h¹(L') = h⁰(L)`**, from `D.duality` over a field. -/
theorem finrank_h1_dual_eq_h0 :
    finrank k (D.N01 ⧸ LinearMap.range (cech2 D.s0 D.s1)) =
      finrank k (LinearMap.ker (cech2 D.r0 D.r1)) :=
  D.duality.cohH1Equiv.finrank_eq.trans ((finrank_coker_dualD D.dP).trans
    D.model.cohH0Equiv.finrank_eq)

end SerreData
end ArithCoh.Deligne
