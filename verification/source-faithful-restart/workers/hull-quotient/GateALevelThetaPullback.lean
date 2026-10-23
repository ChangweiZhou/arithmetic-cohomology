import GateACuspThetaLimit

/-!
# Gate A (source binding): pull-back of the cusp theta element along the `N`-th power map

EtTh, definitions before Proposition 1.1: `Y_M → Y_N` (`N ∣ M`, `k = M/N`) is, on each component
of the special fibre, the `k`-th power map of the coordinate; on a node `x y = q_N` of `Y_N` it is
`x_N ↦ x_M^k`, `y_N ↦ y_M^k`, with the node parameters related by `q_N = q_M^k` (the constants
`K_N = K(ζ_N, q^{1/N})` vary with the level). The fixed cusp section `s1` of `Y_1`, pulled back
to `Y_N`, is the level-`N` cusp element `(x^N-1)(y^N-1)∏_{j≥1}(1-q_N^{jN}x^N)(1-q_N^{jN}y^N)`.

This module proves the purely adic statement behind the comparison: a ring map which sends
`x ↦ x'^k`, `y ↦ y'^k`, `ρ ↦ ρ'^k` and is continuous for the ideals of definition carries the
level-`N` cusp theta element EXACTLY to the level-`k N` cusp theta element (no unit factor).
So the comparison of coefficients between levels is a pull-back along the power map, not a
power identity in one unchanged ring.
-/

noncomputable section

namespace Iut.SourceFaithful.GateALevelThetaPullback

open GateACuspThetaLimit

variable {A A' : Type*} [CommRing A] [CommRing A'] (J : Ideal A) (J' : Ideal A')
  (f : A →+* A') (x y ρ : A) (x' y' ρ' : A') (k N : ℕ)

theorem thetaFactor_level (hx : f x = x' ^ k) (hy : f y = y' ^ k) (hρ : f ρ = ρ' ^ k) (j : ℕ) :
    f (thetaFactor x y ρ N j) = thetaFactor x' y' ρ' (k * N) j := by
  simp only [thetaFactor, map_mul, map_sub, map_one, map_pow, hx, hy, hρ, ← pow_mul]
  ring_nf

theorem partialCorrection_level (hx : f x = x' ^ k) (hy : f y = y' ^ k) (hρ : f ρ = ρ' ^ k)
    (n : ℕ) :
    f (partialCorrection x y ρ N n) = partialCorrection x' y' ρ' (k * N) n := by
  simp only [partialCorrection, map_prod]
  exact Finset.prod_congr rfl fun j _ => thetaFactor_level f x y ρ x' y' ρ' k N hx hy hρ (j + 1)

theorem cuspPoly_level (hx : f x = x' ^ k) (hy : f y = y' ^ k) :
    f (cuspPoly x y N) = cuspPoly x' y' (k * N) := by
  simp only [cuspPoly, map_mul, map_sub, map_one, map_pow, hx, hy, ← pow_mul]

variable [IsAdicComplete J A] [IsAdicComplete J' A']

theorem thetaCorrection_level (hf : J.map f ≤ J') (hx : f x = x' ^ k) (hy : f y = y' ^ k)
    (hρ : f ρ = ρ' ^ k) (hρJ : ρ ∈ J) (hρJ' : ρ' ∈ J') {N : ℕ} (hN : 0 < N) (hkN : 0 < k * N) :
    f (thetaCorrection J x y ρ hρJ hN) = thetaCorrection J' x' y' ρ' hρJ' hkN := by
  apply thetaCorrection_unique J' x' y' ρ' hρJ' hkN
  intro n
  rw [← partialCorrection_level f x y ρ x' y' ρ' k N hx hy hρ n, ← map_sub]
  exact map_pow_mem J J' f hf (thetaCorrection_spec J x y ρ hρJ hN n)

/-- **Level pull-back of the cusp theta element**: the power map carries the level-`N` cusp theta
element exactly to the level-`k N` one. -/
theorem cuspTheta_level (hf : J.map f ≤ J') (hx : f x = x' ^ k) (hy : f y = y' ^ k)
    (hρ : f ρ = ρ' ^ k) (hρJ : ρ ∈ J) (hρJ' : ρ' ∈ J') {N : ℕ} (hN : 0 < N) (hkN : 0 < k * N) :
    f (cuspTheta J x y ρ hρJ hN) = cuspTheta J' x' y' ρ' hρJ' hkN := by
  rw [cuspTheta, cuspTheta, map_mul, cuspPoly_level f x y x' y' k N hx hy,
    thetaCorrection_level J J' f x y ρ x' y' ρ' k hf hx hy hρ hρJ hρJ' hN hkN]

end Iut.SourceFaithful.GateALevelThetaPullback

#print axioms Iut.SourceFaithful.GateALevelThetaPullback.cuspTheta_level
