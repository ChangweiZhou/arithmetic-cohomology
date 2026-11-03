import RequestProject.Deligne.FRR.E08Core
import RequestProject.Faltings.Calculus.FormalArakelovDivisor

/-! # E08 on Faltings' formal Arakelov divisors (worker wF1)

`frrE08_formal_self_pair_zero`: the intersection core `frrE08_self_pair_zero` instantiated on FRR's
divisor type `FormalArakelovDivisor Pr IP` (`RR.Divisor C = FormalArakelovDivisor (RR.Prime C)
(InfinitePlace K)`), with every hypothesis in the shape FRR states it:
* `hmin`: `FaltingsModuliMinimal` (`0 ≤ (p, K)` for vertical primes `p`);
* `hgen`, `hfr`: `FaltingsModuliHasGenus N X 1` and `fibre_right` (via `actual_fibre_right`), which
  give `(K, t·F_w) = 0`;
* `hA01`: `(F_v, K) = (2g − 2)·log q_v` at `g = 1` for the full fibres (A01; OPEN);
* `hK`: `K = P + V + Σ_w c_w F_w` with `V` vertical (A02; OPEN);
* `hP`: `(K, P) = 0` (M5b; OPEN).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Deligne.FRR

open ArithCoh.Faltings ArithCoh.Faltings.Calculus

variable {Pr IP : Type} [Fintype IP] [DecidableEq IP]

/-- Pairing with `K` on the right, as an additive map. -/
def frrE08PairRight {Dv : Type*} [AddCommGroup Dv] (I : AdditiveIntersection Dv) (K : Dv) :
    Dv →+ ℝ :=
  AddMonoidHom.mk' (fun b => I.pair K b) (fun a b => I.add_right K a b)

/-- `(K, t·F_w) = 0` for every `t` at genus one, from `fibre_right` and `FaltingsModuliHasGenus`. -/
theorem frrE08_pair_infiniteFibre_zero (I : AdditiveIntersection (FormalArakelovDivisor Pr IP))
    (K : FormalArakelovDivisor Pr IP) (ε : IP → ℝ)
    (hfr : ∀ (w : IP) (t : ℝ), I.pair K (infiniteFibre Pr IP w t) =
      t * I.pair K (infiniteFibre Pr IP w 1))
    (hgen : ∀ w : IP, I.pair K (infiniteFibre Pr IP w 1) = ε w * (2 * ((1 : ℕ) : ℝ) - 2))
    (c : IP → ℝ) : I.pair K (∑ w : IP, infiniteFibre Pr IP w (c w)) = 0 := by
  change frrE08PairRight I K _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  change I.pair K _ = 0
  rw [hfr, hgen]; norm_num

/-- **E08, `⟨K, K⟩ = 0` at genus one**, on formal Arakelov divisors. -/
theorem frrE08_formal_self_pair_zero (I : AdditiveIntersection (FormalArakelovDivisor Pr IP))
    (K : FormalArakelovDivisor Pr IP) (ε : IP → ℝ) (vertical : Pr → Prop)
    {V : Type} (F : V → Finset Pr) (a : V → Pr → ℕ) (logq : V → ℝ)
    (hpos : ∀ v, ∀ p ∈ F v, 0 < a v p) (hFvert : ∀ v, ∀ p ∈ F v, vertical p)
    (hcover : ∀ p, vertical p → ∃ v, p ∈ F v)
    (hmin : ∀ p, vertical p → 0 ≤ I.pair (finitePrime Pr IP p) K)
    (hfr : ∀ (w : IP) (t : ℝ), I.pair K (infiniteFibre Pr IP w t) =
      t * I.pair K (infiniteFibre Pr IP w 1))
    (hgen : ∀ w : IP, I.pair K (infiniteFibre Pr IP w 1) = ε w * (2 * ((1 : ℕ) : ℝ) - 2))
    (hA01 : ∀ v, I.pair (∑ p ∈ F v, (a v p : ℤ) • finitePrime Pr IP p) K =
      (2 * ((1 : ℕ) : ℝ) - 2) * logq v)
    (P : FormalArakelovDivisor Pr IP) (t : Finset Pr) (z : Pr → ℤ) (c : IP → ℝ)
    (ht : ∀ p ∈ t, vertical p)
    (hK : K = P + ∑ p ∈ t, z p • finitePrime Pr IP p + ∑ w : IP, infiniteFibre Pr IP w (c w))
    (hP : I.pair K P = 0) : I.pair K K = 0 := by
  refine frrE08_self_pair_zero I (finitePrime Pr IP) K P _ t z hK hP
    (frrE08_pair_infiniteFibre_zero I K ε hfr hgen c) ?_
  intro p hp
  obtain ⟨v, hv⟩ := hcover p (ht p hp)
  refine ⟨F v, a v, hv, hpos v, fun q hq => hmin q (hFvert v q hq), ?_⟩
  rw [hA01]; norm_num

end ArithCoh.Deligne.FRR
