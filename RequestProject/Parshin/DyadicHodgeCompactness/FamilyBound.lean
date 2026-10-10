import RequestProject.Parshin.DyadicHodgeCompactness.CompactBounds
import RequestProject.Parshin.DyadicHodgeCompactness.Ledger

set_option autoImplicit false
namespace ArithCoh.Parshin.DyadicHodgeCompactness

/-- End-to-end conditional family bound. Continuity, compactness and the actual
stable-order chart dictionary are hypotheses; the arithmetic conclusion is proved.
A can be specialized to log(2*pi^4) after supplying the correctly normalized
delta lower bound. -/
theorem compact_family_thickness_bound {X Y P : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (K : Set X) (L : Set Y) (hK : IsCompact K) (hL : IsCompact L)
    (f : X → ℝ) (g : Y → ℝ) (hf : ContinuousOn f K) (hg : ContinuousOn g L)
    (kappa height Dodd D₂ delta : P → ℝ) (C₀ A : ℝ)
    (cover : ∀ p, (∃ x ∈ K, kappa p = f x) ∨ (∃ y ∈ L, kappa p = g y))
    (hh : ∀ p, height p ≤ Dodd p/4+kappa p+C₀)
    (hd : ∀ p, -6*A ≤ delta p)
    (ho : ∀ p, 0 ≤ Dodd p) (h₂ : ∀ p, 0 ≤ D₂ p) :
    ∃ M : ℕ, ∀ p, 3*height p ≤ Dodd p+D₂ p+delta p+
      (3*C₀+9*(M : ℝ)*Real.log 2+6*A) := by
  obtain ⟨M, hM⟩ := covered_dyadic_correction_bound K L hK hL f g hf hg kappa cover
  exact ⟨M, fun p => fixed_pencil_thickness_bound
    (height p) (Dodd p) (D₂ p) (delta p) (kappa p) C₀ M A
    (hh p) (hM p) (hd p) (ho p) (h₂ p)⟩

end ArithCoh.Parshin.DyadicHodgeCompactness
