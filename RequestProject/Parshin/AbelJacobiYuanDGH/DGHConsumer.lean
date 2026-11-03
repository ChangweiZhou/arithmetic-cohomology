module
public import RequestProject.Parshin.AbelJacobiYuanDGH.Pairing
public import RequestProject.Parshin.YuanDGHThickness.HeightConsumer
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.AbelJacobiYuanDGH

/-- Reuse the previous thickness consumer with the intrinsic pairing cost.
Poincare comparison identifies that cost, but does not produce a controlled
tuple in the DGH open locus: that essential hypothesis is retained explicitly. -/
theorem dgh_intrinsic_pairing_consumer
    {C P V B : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup B] [Module ℚ B]
    (pair : Pairing (V := V) (B := B)) (deg : V →ₗ[ℚ] ℚ)
    (theta : V → B) (evaluate : B →ₗ[ℚ] ℝ) (D : C → P → V)
    (allowed : C → Prop) (good : C → P → Prop)
    (h T : C → ℝ) (c1 c2 a b wall : ℝ)
    (hc1 : 0 < c1) (hratio : 3*a ≤ c1)
    (hPD : ∀ x, deg x = 0 → theta x = -pair x x)
    (hdeg : ∀ c p, good c p → deg (D c p) = 0)
    (hlower : ∀ c p, good c p → c1*h c-c2 ≤ evaluate (theta (D c p)))
    (hproducer : ∀ c, allowed c → ∃ p, good c p ∧
      -evaluate (pair (D c p) (D c p)) ≤ a*T c+b)
    (hwall : ∀ c, allowed c → wall ≤ T c) :
    ∀ c, allowed c → 3*h c-T c ≤ (3*(b+c2)+(3*a-c1)*wall)/c1 := by
  have hp : ∀ c, allowed c → ∃ p, good c p ∧ evaluate (theta (D c p)) ≤ a*T c+b := by
    intro c hc
    obtain ⟨p, hg, hb⟩ := hproducer c hc
    refine ⟨p, hg, ?_⟩
    rw [hPD _ (hdeg c p hg), map_neg]
    exact hb
  exact ArithCoh.Parshin.YuanDGHThickness.dgh_with_tuple_producer
    allowed good h T (fun c p => evaluate (theta (D c p))) c1 c2 a b wall
    hc1 hratio hlower hp hwall

end ArithCoh.Parshin.AbelJacobiYuanDGH
