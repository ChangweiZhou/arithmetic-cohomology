import RequestProject.Parshin.Envelope.GraphEnergy

/-! Fixed-charge electrical jumps. These are not the canonical epsilon jump:
the vertex charge is held fixed throughout the three Poisson equations. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.IterationTwentyFive
open Envelope
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

theorem flowEnergy_add (a b : E → ℝ) (f : E → ℝ) :
    flowEnergy (fun e => a e + b e) f = flowEnergy a f + flowEnergy b f := by
  unfold flowEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- The three potentials solve the same charge; the exact excess consists of
actual differences of optimal currents, not a stipulated error term. -/
theorem current_jump_identity (src dst : E → V) (a b : E → ℝ)
    (ha : ∀ e, 0 < a e) (hb : ∀ e, 0 < b e) (ua ub us : V → ℝ)
    (hsa : ∀ v, laplacian src dst (fun e => a e+b e) us v = laplacian src dst a ua v)
    (hsb : ∀ v, laplacian src dst (fun e => a e+b e) us v = laplacian src dst b ub v) :
    potentialEnergy src dst (fun e => a e+b e) us -
      potentialEnergy src dst a ua - potentialEnergy src dst b ub =
    flowEnergy a (fun e => current src dst (fun e => a e+b e) us e-current src dst a ua e) +
    flowEnergy b (fun e => current src dst (fun e => a e+b e) us e-current src dst b ub e) := by
  have h1 := flow_energy_decomposition src dst a (fun e => (ha e).ne') ua
    (current src dst (fun e => a e+b e) us) hsa
  have h2 := flow_energy_decomposition src dst b (fun e => (hb e).ne') ub
    (current src dst (fun e => a e+b e) us) hsb
  have h3 := energy_current src dst (fun e => a e+b e)
    (fun e => (add_pos (ha e) (hb e)).ne') us
  rw [flowEnergy_add] at h3
  linarith

theorem current_jump_nonneg (src dst : E → V) (a b : E → ℝ)
    (ha : ∀ e, 0 < a e) (hb : ∀ e, 0 < b e) (ua ub us : V → ℝ)
    (hsa : ∀ v, laplacian src dst (fun e => a e+b e) us v = laplacian src dst a ua v)
    (hsb : ∀ v, laplacian src dst (fun e => a e+b e) us v = laplacian src dst b ub v) :
    0 ≤ potentialEnergy src dst (fun e => a e+b e) us -
      potentialEnergy src dst a ua - potentialEnergy src dst b ub := by
  rw [current_jump_identity src dst a b ha hb ua ub us hsa hsb]
  exact add_nonneg (flowEnergy_nonneg a (fun e => (ha e).le) _)
    (flowEnergy_nonneg b (fun e => (hb e).le) _)

theorem current_jump_zero_iff (src dst : E → V) (a b : E → ℝ)
    (ha : ∀ e, 0 < a e) (hb : ∀ e, 0 < b e) (ua ub us : V → ℝ)
    (hsa : ∀ v, laplacian src dst (fun e => a e+b e) us v = laplacian src dst a ua v)
    (hsb : ∀ v, laplacian src dst (fun e => a e+b e) us v = laplacian src dst b ub v) :
    (potentialEnergy src dst (fun e => a e+b e) us -
      potentialEnergy src dst a ua - potentialEnergy src dst b ub = 0) ↔
    (current src dst (fun e => a e+b e) us = current src dst a ua ∧
     current src dst (fun e => a e+b e) us = current src dst b ub) := by
  have hid := current_jump_identity src dst a b ha hb ua ub us hsa hsb
  constructor
  · intro hz
    have hn1 := flowEnergy_nonneg a (fun e => (ha e).le)
      (fun e => current src dst (fun e => a e+b e) us e-current src dst a ua e)
    have hn2 := flowEnergy_nonneg b (fun e => (hb e).le)
      (fun e => current src dst (fun e => a e+b e) us e-current src dst b ub e)
    have z1 : flowEnergy a (fun e => current src dst (fun e => a e+b e) us e-current src dst a ua e)=0 := by linarith
    have z2 : flowEnergy b (fun e => current src dst (fun e => a e+b e) us e-current src dst b ub e)=0 := by linarith
    constructor
    · apply current_unique src dst a ha ua _ hsa
      rw [flow_energy_decomposition src dst a (fun e => (ha e).ne') ua _ hsa, z1, add_zero]
    · apply current_unique src dst b hb ub _ hsb
      rw [flow_energy_decomposition src dst b (fun e => (hb e).ne') ub _ hsb, z2, add_zero]
  · rintro ⟨h1,h2⟩
    rw [hid]
    have z1 : (fun e => current src dst (fun e => a e+b e) us e-current src dst a ua e) = (fun _ => 0) := by funext e; rw [h1]; simp
    have z2 : (fun e => current src dst (fun e => a e+b e) us e-current src dst b ub e) = (fun _ => 0) := by funext e; rw [h2]; simp
    rw [z1,z2]
    simp [flowEnergy]

/-- Solved currents are unique for their charge even if potentials differ by
constants on connected components. No connectivity hypothesis is needed. -/
theorem currents_equal_of_charge (src dst : E → V) (a : E → ℝ)
    (ha : ∀ e,0<a e) (u v : V → ℝ)
    (hc : ∀ x,laplacian src dst a u x=laplacian src dst a v x) :
    current src dst a u=current src dst a v := by
  have h1 := current_minimal src dst a ha u (current src dst a v) (fun x => (hc x).symm)
  have h2 := current_minimal src dst a ha v (current src dst a u) hc
  rw [energy_current src dst a (fun e => (ha e).ne')] at h1 h2
  apply current_unique src dst a ha v _ hc
  rw [energy_current src dst a (fun e => (ha e).ne')]
  exact le_antisymm h1 h2

/-- Equivalent zero criterion expressed using the two original optimal
currents, as in the handoff. -/
theorem current_jump_zero_iff_original (src dst : E → V) (a b : E → ℝ)
    (ha : ∀ e,0<a e) (hb : ∀ e,0<b e) (ua ub us : V → ℝ)
    (hsa : ∀ v,laplacian src dst (fun e => a e+b e) us v=laplacian src dst a ua v)
    (hsb : ∀ v,laplacian src dst (fun e => a e+b e) us v=laplacian src dst b ub v) :
    (potentialEnergy src dst (fun e => a e+b e) us-
      potentialEnergy src dst a ua-potentialEnergy src dst b ub=0) ↔
      current src dst a ua=current src dst b ub := by
  rw [current_jump_zero_iff src dst a b ha hb ua ub us hsa hsb]
  constructor
  · rintro ⟨h1,h2⟩
    exact h1.symm.trans h2
  · intro hc
    have hsum : current src dst (fun e => a e+b e) (fun v => ua v+ub v)=current src dst a ua := by
      funext e
      have he := congrFun hc e
      have h1 := (ha e).ne'
      have h2 := (hb e).ne'
      have h3 := (add_pos (ha e) (hb e)).ne'
      unfold current gradient at he ⊢
      field_simp at he ⊢
      nlinarith
    have heq := currents_equal_of_charge src dst (fun e => a e+b e)
      (fun e => add_pos (ha e) (hb e)) us (fun v => ua v+ub v)
      (fun v => by change laplacian src dst (fun e => a e+b e) us v = _;
                   unfold laplacian; rw [hsum]; exact hsa v)
    have heqa := heq.trans hsum
    exact ⟨heqa,heqa.trans hc⟩

end ArithCoh.Parshin.IterationTwentyFive
