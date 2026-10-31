import RequestProject.Faltings.RRVariation

/-! # C01 (§5, p.410), intersection-theoretic part (worker wF1)

For a vertical prime `D` over `v` with residue size `q_v`, adjunction reads
`(D, D) + (D, K) = −2·χ_{κ(v)}(O_D)·log q_v` (OPEN: needs `ω_D = (ω ⊗ O(D))|_D` and
`deg ω_D = −2χ(O_D)` on the curve `D/κ(v)`). Proved here over any `AdditiveIntersection`:
* `frrC01_genus_of_adjunction`: from that identity, with `p_a(D) = 1 − χ(O_D)`,
  `p_a(D) − 1 = ((D, D) + (D, K)) / (2 log q_v)`;
* `frrC01_no_exceptional`: under FRR's minimality `0 ≤ (D, K)` (`FaltingsModuliMinimal`) there is no
  exceptional curve, i.e. no `D` with `(D, K) = −[κ_D : κ_v]·log q_v`, `[κ_D : κ_v] > 0`, `q_v > 1`;
* `frrC01_exceptional_of_adjunction`: conversely an adjunction-`(−1)`-curve
  (`(D, D) = (D, K) < 0`, `χ(O_D) = d`) has `(D, K) = −d·log q_v`.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Deligne.FRR

open ArithCoh.Faltings

variable {Dv : Type*} [AddCommGroup Dv] (I : AdditiveIntersection Dv)

/-- **Genus formula of C01** from adjunction: `p_a(D) − 1 = ((D,D) + (D,K)) / (2 log q_v)`. -/
theorem frrC01_genus_of_adjunction (D K : Dv) (χ logq : ℝ) (hq : logq ≠ 0)
    (hadj : I.pair D D + I.pair D K = -2 * χ * logq) :
    (1 - χ) - 1 = (I.pair D D + I.pair D K) / (2 * logq) := by
  rw [hadj]; field_simp; ring

/-- **No exceptional curves under minimality.** -/
theorem frrC01_no_exceptional (D K : Dv) (d : ℕ) (logq : ℝ) (hd : 0 < d) (hq : 0 < logq)
    (hmin : 0 ≤ I.pair D K) (hexc : I.pair D K = -(d : ℝ) * logq) : False := by
  have : (0 : ℝ) < (d : ℝ) * logq := mul_pos (by exact_mod_cast hd) hq
  linarith

/-- An adjunction `(−1)`-curve, `(D, D) = (D, K)` and `χ(O_D) = d`, has `(D, K) = −d·log q_v`. -/
theorem frrC01_exceptional_of_adjunction (D K : Dv) (d logq : ℝ)
    (hadj : I.pair D D + I.pair D K = -2 * d * logq) (hDD : I.pair D D = I.pair D K) :
    I.pair D K = -d * logq := by
  linarith

end ArithCoh.Deligne.FRR
