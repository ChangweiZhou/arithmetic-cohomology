import RequestProject.Parshin.StablePacketBridge.Coordinates

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace ArithCoh.Parshin.StablePacketBridge
open CompactPlucker

/-- The positive stable limit is a consequence of normalized evaluation convergence
and nonzero endpoint minors, not a hypothesis about the final cost. -/
theorem stable_normalized_limit {ι : Type*} {F : Filter ι} {m : ℕ}
    (A : ι→Matrix (Fin m) (Fin 3) ℂ) (E : ι→Matrix (Fin m) (Fin 6) ℂ)
    (A0 : Matrix (Fin m) (Fin 3) ℂ) (E0 : Matrix (Fin m) (Fin 6) ℂ)
    (s : ι→ℂ) (r : ℂ) (hu : ‖1-r‖=1) (hs : ∀ i, s i ≠ 0)
    (hA : Tendsto A F (𝓝 A0)) (hE : Tendsto E F (𝓝 E0))
    (j1 : Fin 3 ↪o Fin m) (j2 : Fin 6 ↪o Fin m)
    (h1 : (A0.submatrix j1 id).det ≠ 0) (h2 : (E0.submatrix j2 id).det ≠ 0) :
    Tendsto (fun i => packetNorm (E i*quadraticFrame r (s i)) /
      (‖s i‖*packetNorm (A i)^4)) F
      (𝓝 (packetNorm E0/packetNorm A0^4)) ∧
      0<packetNorm E0/packetNorm A0^4 := by
  have ha := continuous_packet_norm.continuousAt.tendsto.comp hA
  have he := continuous_packet_norm.continuousAt.tendsto.comp hE
  have hp1 := packet_norm_positive A0 j1 h1
  have hp2 := packet_norm_positive E0 j2 h2
  constructor
  · simp_rw [normalized_cost _ _ r _ hu (hs _)]
    exact he.div (ha.pow 4) (pow_ne_zero _ hp1.ne')
  · positivity

end ArithCoh.Parshin.StablePacketBridge
