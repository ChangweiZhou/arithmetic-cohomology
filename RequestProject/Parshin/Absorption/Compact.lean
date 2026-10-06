module
public import RequestProject.Parshin.Absorption.Quotients
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Absorption

theorem compact_bounds {s a : ℝ} (hs : |s| ≤ 1/4) (ha : |a| ≤ 1) :
    0 < j0 a ∧ j0 a ≤ 16*13^3/9 ∧ 0 < j1 s a ∧ j1 s a ≤ 42592000/169 := by
  obtain ⟨hal,hau⟩ := abs_le.mp ha
  have ha2 : a^2 ≤ 1 := by nlinarith [sq_abs a,abs_nonneg a]
  have hs2 : s^2 ≤ 1/16 := by nlinarith [sq_abs s,abs_nonneg s]
  have hf := Tangential.shape_bounds hs ha
  have hL : 13/16 ≤ L s a := hf.1
  have hR : 1 ≤ Rfactor s a := hf.2.2.1
  have hZl : 7 ≤ 10+3*a-3*(a^2-4)*s^2 := by nlinarith [sq_nonneg s]
  have hZu : 10+3*a-3*(a^2-4)*s^2 ≤ 55/4 := by
    nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg s)]
  have h0d : 9 ≤ (a^2-4)^2 := by nlinarith [sq_nonneg a]
  have h0n : 16*(a^2+12)^3 ≤ 16*13^3 := by gcongr; nlinarith [sq_nonneg a]
  have h0dp : 0 < (a^2-4)^2 := by linarith
  have h0p : 0 < j0 a := by unfold j0; positivity
  have h0u : j0 a ≤ 16*13^3/9 := by
    unfold j0; apply (div_le_iff₀ h0dp).mpr
    nlinarith
  have h1d : 169/256 ≤ (a+2)*(a-2)^2*Rfactor s a*(L s a)^2 := by
    have hA : 1 ≤ a+2 := by linarith
    have hB : 1 ≤ (a-2)^2 := by nlinarith
    calc (169/256:ℝ) = 1*1*1*(13/16)^2 := by norm_num
         _ ≤ (a+2)*(a-2)^2*Rfactor s a*(L s a)^2 := by gcongr
  have h1dp : 0 < (a+2)*(a-2)^2*Rfactor s a*(L s a)^2 := by linarith
  have h1n : 64*(10+3*a-3*(a^2-4)*s^2)^3 ≤ 64*(55/4)^3 := by gcongr
  have h1p : 0 < j1 s a := by unfold j1; exact div_pos (by positivity) h1dp
  have h1u : j1 s a ≤ 42592000/169 := by
    unfold j1; apply (div_le_iff₀ h1dp).mpr; nlinarith
  exact ⟨h0p,h0u,h1p,h1u⟩

theorem quotient_compact_range {s a : ℝ} (hs : |s| ≤ 1/4) (ha : |a| ≤ 1) :
    |j0 a| ≤ 300000 ∧ |j1 s a| ≤ 300000 := by
  obtain ⟨hp,hu,hp1,hu1⟩ := compact_bounds hs ha
  rw [abs_of_pos hp,abs_of_pos hp1]
  constructor <;> linarith

/-- The continuous positive modular discriminant norm, rather than a height
bound, is the analytic realization input. -/
theorem compact_elliptic_height {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (norm : X → ℝ) (hcont : Continuous norm) (hpos : ∀ x, 0 < norm x) :
    ∃ B : ℝ, ∀ x : X, ∀ h Δ : ℝ, 12*h = Δ-Real.log (norm x) → |12*h-Δ| ≤ B := by
  have hc : Continuous (fun x => Real.log (norm x)) := hcont.log (fun x => (hpos x).ne')
  obtain ⟨B,hB⟩ := ArithCoh.Parshin.Atlas.compact_remainder_bound hc
  refine ⟨B,?_⟩
  intro x h Δ hs
  have he : 12*h-Δ = -Real.log (norm x) := by linarith
  rw [he,abs_neg]; exact hB x
end ArithCoh.Parshin.Absorption
