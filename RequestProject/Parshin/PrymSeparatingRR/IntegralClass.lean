import RequestProject.Parshin.PrymSeparatingRR.Expansion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymSeparatingRR

/-- Integral class consequence of supplied twelfth-power comparisons. It holds
in an arbitrary abelian group, retaining torsion, and does not construct a
geometric extending isometry from rational Picard data. -/
theorem integral_packet_class {G : Type*} [AddCommGroup G]
    (ordinary target boundary : G) (roots : Fin 63 → G)
    (ht : 12 • target = 156 • ordinary - 12 • boundary)
    (hr : ∀ i, 12 • roots i = 12 • ordinary) :
    12 • (63 • target - 6 • ∑ i, roots i) =
      5292 • ordinary - 756 • boundary := by
  have hs : 12 • (∑ i, roots i) = 756 • ordinary := by
    rw [Finset.smul_sum]
    simp_rw [hr]
    simp [← smul_assoc]
  calc
    _ = 63 • (12 • target) - 6 • (12 • ∑ i, roots i) := by
      simp [smul_sub, smul_smul, Nat.mul_comm]
    _ = 5292 • ordinary - 756 • boundary := by
      rw [ht, hs]
      simp only [smul_sub, smul_smul]
      abel

/-- Exact scalar norm ledger of the integral packet with all comparison errors. -/
theorem packet_log_ledger (a₁ a₂ L : ℝ) (a e : Fin 63 → ℝ) (e₂ : ℝ)
    (h₂ : a₂ = 13*a₁-L+e₂) (hη : ∀ i, a i = a₁+e i) :
    (63*a₂-6*(∑ i, a i))/63 = 7*a₁-L+e₂-(2/21)*(∑ i, e i) := by
  simp_rw [hη]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h₂]
  ring

end ArithCoh.Parshin.PrymSeparatingRR
