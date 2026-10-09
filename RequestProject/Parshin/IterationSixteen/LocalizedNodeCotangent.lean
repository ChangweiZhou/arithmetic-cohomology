import RequestProject.Parshin.IterationSixteen.IdealSquareObstruction
import Mathlib.RingTheory.Localization.AtPrime.Basic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationSixteen

/-- The actual local ambient ring at a listed residual point. -/
abbrev NodeLocal (i : Fin 14) := Localization.AtPrime (nodePointIdeal i)

theorem node_jet_unit_off_point (i : Fin 14) {q : NodeAmbient}
    (hq : q ∉ nodePointIdeal i) : IsUnit (nodeJetEvaluation i q) := by
  letI : NeZero (nodePrime i^2) := ⟨pow_ne_zero 2 (node_primes_prime i).ne_zero⟩
  obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (nodeJetEvaluation i q)
  have hres : (n : ZMod (nodePrime i)) ≠ 0 := by
    intro hz
    apply hq
    change nodeJetReduction i (nodeJetEvaluation i q) = 0
    rw [← hn, map_natCast]
    exact hz
  have hnd : ¬ nodePrime i ∣ n := by
    intro hd
    exact hres ((CharP.cast_eq_zero_iff (ZMod (nodePrime i)) (nodePrime i) n).mpr hd)
  have hcop : n.Coprime (nodePrime i) :=
    ((node_primes_prime i).coprime_iff_not_dvd.mpr hnd).symm
  rw [← hn, ZMod.isUnit_iff_coprime]
  exact (Nat.coprime_pow_right_iff (by decide : 0 < (2 : ℕ)) n (nodePrime i)).mpr hcop

theorem node_point_square_jet_zero (i : Fin 14) {q : NodeAmbient}
    (hq : q ∈ (nodePointIdeal i)^2) : nodeJetEvaluation i q = 0 := by
  have hle : Ideal.map (nodeJetEvaluation i) ((nodePointIdeal i)^2) ≤
      (Ideal.span ({(nodePrime i : ZMod (nodePrime i^2))} :
        Set (ZMod (nodePrime i^2))))^2 := by
    simp only [pow_two, Ideal.map_mul]
    exact Ideal.mul_mono (jet_map_point_le i) (jet_map_point_le i)
  rw [jet_principal_square_zero] at hle
  simpa using hle (Ideal.mem_map_of_mem (nodeJetEvaluation i) hq)

theorem localized_equation_mem_maximal (i : Fin 14) :
    algebraMap NodeAmbient (NodeLocal i) (shiftedNodeEquation i) ∈
      IsLocalRing.maximalIdeal (NodeLocal i) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  exact Ideal.mem_map_of_mem _ (shifted_equation_mem_point i)

/-- Localization does not kill the nonzero cotangent class: every denominator
outside the point ideal is a unit modulo p squared. This is a concrete local
ring statement, without assuming a hypersurface regularity conclusion. -/
theorem localized_equation_not_maximal_square (i : Fin 14) :
    algebraMap NodeAmbient (NodeLocal i) (shiftedNodeEquation i) ∉
      (IsLocalRing.maximalIdeal (NodeLocal i))^2 := by
  intro hf
  rw [← Localization.AtPrime.map_eq_maximalIdeal] at hf
  have hf' : algebraMap NodeAmbient (NodeLocal i) (shiftedNodeEquation i) ∈
      Ideal.map (algebraMap NodeAmbient (NodeLocal i)) ((nodePointIdeal i)^2) := by
    simpa only [pow_two, Ideal.map_mul] using hf
  obtain ⟨s, hs, hsf⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (nodePointIdeal i).primeCompl (NodeLocal i)
      ((nodePointIdeal i)^2) (shiftedNodeEquation i)).mp hf'
  have hu := node_jet_unit_off_point i (q := s) hs
  have hz := node_point_square_jet_zero i hsf
  rw [map_mul] at hz
  exact node_jet_nonzero i (hu.mul_left_cancel (by simpa using hz))

theorem localized_equation_cotangent_certificate (i : Fin 14) :
    algebraMap NodeAmbient (NodeLocal i) (shiftedNodeEquation i) ∈
      IsLocalRing.maximalIdeal (NodeLocal i) ∧
    algebraMap NodeAmbient (NodeLocal i) (shiftedNodeEquation i) ∉
      (IsLocalRing.maximalIdeal (NodeLocal i))^2 :=
  ⟨localized_equation_mem_maximal i, localized_equation_not_maximal_square i⟩

end ArithCoh.Parshin.IterationSixteen
