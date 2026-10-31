module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984, p.421–422: actual dimension-only ball-packing bound

The earlier reverse zeta modules require a class-INDEPENDENT count
of sections in each norm-dyadic shell. Here the counting theorem is
PROVED from genuine finite-dimensional Haar volume, rather than
assumed as an unexplained field `hCount`.

If a finite set S of points in a real N-dimensional normed vector
space satisfies
  dist(x,y) >= m > 0  for distinct x,y in S,
  ‖x‖ < R  for every x in S,
then disjoint open balls B(x,m/2) lie inside B(0,R+m/2).
Finite additivity plus the Mathlib-proved Haar ball-volume scaling
gives

    #S * (m/2)^N <= (R+m/2)^N
and therefore
    #S <= (1+2R/m)^N.

In particular for R=m*2^(j+1):
    #S <= 5^N * 2^(j N).

The only explicit measure input is a strictly positive REAL Haar mass
of the unit ball; for a nonzero Haar measure in a finite-dimensional
normed space this is the standard open-positive/local-finiteness
property, NOT a counting or packing hypothesis. The measure itself
is the genuine additive Haar measure; local finiteness on compacts is
a standard class, not an assumed packing assertion.

The original arithmetic-geometry attachment must still identify the
section norms with the actual global L² space and recover each unit
orbit exactly once. This isolated file neither assumes nor proves
the global divisor zeta statement. Pending pinned-Lean typecheck.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [μ.IsAddHaarMeasure]
  [IsFiniteMeasureOnCompacts μ]

/-- Finite-dimensional Haar ball volumes, converted from ENNReal
to an ordinary real measure. No arbitrary volume-scaling axiom. -/
private theorem haar_ball_real_scaling (x : V) {r : ℝ}
    (hr : 0 < r) :
    μ.real (Metric.ball x r) =
      r ^ Module.finrank ℝ V * μ.real (Metric.ball (0 : V) 1) := by
  change (μ (Metric.ball x r)).toReal =
    r ^ Module.finrank ℝ V *
      (μ (Metric.ball (0 : V) 1)).toReal
  rw [Measure.addHaar_ball_of_pos μ x hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

/-- Genuine Haar-measure packing. The proof DOES NOT assume a
packing-number or finite-shell cardinality estimate. -/
theorem haar_separated_finset_card_mul_bound
    (S : Finset V) (m R : ℝ)
    (hm : 0 < m) (hR : 0 ≤ R)
    (hSeparated : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → m ≤ dist x y)
    (hBound : ∀ x ∈ S, ‖x‖ < R)
    (hUnit : 0 < μ.real (Metric.ball (0 : V) 1)) :
    (S.card : ℝ) * (m / 2) ^ Module.finrank ℝ V ≤
      (R + m / 2) ^ Module.finrank ℝ V := by
  let small := m / 2
  let big := R + small
  have hsmall : 0 < small := by dsimp [small]; linarith
  have hbig : 0 < big := by dsimp [big]; linarith
  have hpair :
      (S : Set V).PairwiseDisjoint
        (fun x : V => Metric.ball x small) := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hzx hzy
    have hdx : dist z x < small := (Metric.mem_ball.mp hzx)
    have hdy : dist z y < small := (Metric.mem_ball.mp hzy)
    have hxyBound := hSeparated x hx y hy hxy
    have htri := dist_triangle x z y
    have hsym : dist x z = dist z x := dist_comm x z
    dsimp [small] at hdx hdy
    linarith
  have hsubset :
      (⋃ x ∈ S, Metric.ball x small) ⊆ Metric.ball (0 : V) big := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨x, hz⟩
    rcases Set.mem_iUnion.mp hz with ⟨hx, hzx⟩
    have hxbound := hBound x hx
    have hsmallz : dist z x < small := Metric.mem_ball.mp hzx
    have htri := dist_triangle z x (0 : V)
    have hnorm : dist x (0 : V) = ‖x‖ := dist_zero_right x
    apply Metric.mem_ball.mpr
    dsimp [big]
    rw [hnorm] at htri
    linarith
  have hmeasure :
      μ.real (⋃ x ∈ S, Metric.ball x small) =
        ∑ x ∈ S, μ.real (Metric.ball x small) := by
    exact measureReal_biUnion_finset hpair
      (fun _ _ => measurableSet_ball)
      (fun _ _ => by finiteness)
  let unit : ℝ := μ.real (Metric.ball (0 : V) 1)
  have hsum :
      (∑ x ∈ S, μ.real (Metric.ball x small)) =
      (S.card : ℝ) * (small ^ Module.finrank ℝ V * unit) := by
    calc
      _ = ∑ _x ∈ S, (small ^ Module.finrank ℝ V * unit) := by
        apply Finset.sum_congr rfl
        intro x _
        exact haar_ball_real_scaling μ x hsmall
      _ = (S.card : ℝ) * (small ^ Module.finrank ℝ V * unit) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hmeasureMono :
      μ.real (⋃ x ∈ S, Metric.ball x small) ≤
        μ.real (Metric.ball (0 : V) big) :=
    measureReal_mono hsubset (by finiteness)
  have htotal :
      ((S.card : ℝ) * small ^ Module.finrank ℝ V) * unit ≤
        (big ^ Module.finrank ℝ V) * unit := by
    calc
      _ = (S.card : ℝ) *
          (small ^ Module.finrank ℝ V * unit) := by ring
      _ = ∑ x ∈ S, μ.real (Metric.ball x small) := hsum.symm
      _ = μ.real (⋃ x ∈ S, Metric.ball x small) := hmeasure.symm
      _ ≤ μ.real (Metric.ball (0 : V) big) := hmeasureMono
      _ = big ^ Module.finrank ℝ V * unit :=
        haar_ball_real_scaling μ 0 hbig
  have hcancel :
      (S.card : ℝ) * small ^ Module.finrank ℝ V ≤
        big ^ Module.finrank ℝ V :=
    (mul_le_mul_iff_of_pos_right (by simpa only [unit] using hUnit)).mp htotal
  simpa only [small, big] using hcancel

/-- Explicit dimension-only cardinality, independent of the
lattice's covolume or shape. -/
theorem haar_separated_finset_card_le_pow
    (S : Finset V) (m R : ℝ)
    (hm : 0 < m) (hR : 0 ≤ R)
    (hSeparated : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → m ≤ dist x y)
    (hBound : ∀ x ∈ S, ‖x‖ < R)
    (hUnit : 0 < μ.real (Metric.ball (0 : V) 1)) :
    (S.card : ℝ) ≤
      (1 + 2 * R / m) ^ Module.finrank ℝ V := by
  have hPack := haar_separated_finset_card_mul_bound
    μ S m R hm hR hSeparated hBound hUnit
  have hSmall : 0 < m/2 := by linarith
  have hPow : 0 < (m/2)^Module.finrank ℝ V := pow_pos hSmall _
  have hdiv :
      (S.card : ℝ) ≤
        ((R+m/2)/(m/2))^Module.finrank ℝ V := by
    have hh := (le_div_iff₀ hPow).2 hPack
    simpa only [div_pow] using hh
  have hRatio : (R+m/2)/(m/2) = 1+2*R/m := by
    field_simp [ne_of_gt hm]
    ring
  simpa only [hRatio] using hdiv

/-- Explicit dyadic packing with the 5^N factor of the Z13
uniform residue estimate. No assumption of the shell count. -/
theorem haar_dyadic_shell_card_le
    (S : Finset V) (m : ℝ) (j : ℕ)
    (hm : 0 < m)
    (hSeparated : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → m ≤ dist x y)
    (hBound : ∀ x ∈ S, ‖x‖ < m*(2:ℝ)^(j+1))
    (hUnit : 0 < μ.real (Metric.ball (0 : V) 1)) :
    (S.card : ℝ) ≤ (5:ℝ) ^ Module.finrank ℝ V *
      Real.exp ((j : ℝ) * (Module.finrank ℝ V : ℝ) * Real.log 2) := by
  let N := Module.finrank ℝ V
  have hR : 0 ≤ m*(2:ℝ)^(j+1) := by positivity
  have hCount := haar_separated_finset_card_le_pow μ S
    m (m*(2:ℝ)^(j+1)) hm hR hSeparated hBound hUnit
  have hNpow : (1:ℝ) ≤ (2:ℝ)^j :=
    one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hRratio :
      1 + 2 * (m*(2:ℝ)^(j+1))/m =
        1 + 4*(2:ℝ)^j := by
    rw [pow_succ]
    field_simp [ne_of_gt hm]
    ring
  have hBase : 1 + 4*(2:ℝ)^j ≤ 5*(2:ℝ)^j := by
    linarith
  have hbaseNonneg : 0 ≤ 1+4*(2:ℝ)^j := by positivity
  have hPower :
      (1+4*(2:ℝ)^j)^N ≤ (5*(2:ℝ)^j)^N :=
    pow_le_pow_left₀ hbaseNonneg hBase N
  have hExp :
      ((2:ℝ)^j)^N =
        Real.exp ((j:ℝ)*(N:ℝ)*Real.log 2) := by
    rw [← pow_mul]
    have hh : ((j:ℝ)*(N:ℝ))*Real.log 2 =
        ((j*N:ℕ):ℝ)*Real.log 2 := by push_cast; ring
    rw [hh, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
  calc
    (S.card : ℝ) ≤
        (1+4*(2:ℝ)^j)^N := by simpa only [hRratio] using hCount
    _ ≤ (5*(2:ℝ)^j)^N := hPower
    _ = (5:ℝ)^N * Real.exp
        ((j:ℝ)*(N:ℝ)*Real.log 2) := by
      rw [mul_pow, hExp]


/-- The same dyadic shell count with ONE ambient rank bound N.
This avoids falsely assuming that h⁰(D) is constant as the divisor
class varies. For the original Theorem 8, N is the maximal real
rank [K:Q] * sup_D h⁰(X_K,O(D)) over all relevant classes. -/
theorem haar_dyadic_shell_card_le_maxrank
    (S : Finset V) (m : ℝ) (j N : ℕ)
    (hm : 0 < m)
    (hRank : Module.finrank ℝ V ≤ N)
    (hSeparated : ∀ x ∈ S, ∀ y ∈ S,
      x ≠ y → m ≤ dist x y)
    (hBound : ∀ x ∈ S, ‖x‖ < m*(2:ℝ)^(j+1))
    (hUnit : 0 < μ.real (Metric.ball (0 : V) 1)) :
    (S.card : ℝ) ≤
      (5:ℝ)^N * Real.exp ((j:ℝ)*(N:ℝ)*Real.log 2) := by
  have hExact := haar_dyadic_shell_card_le μ
    S m j hm hSeparated hBound hUnit
  have hPow : (5:ℝ)^Module.finrank ℝ V ≤ (5:ℝ)^N :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) hRank
  have hlog : 0 ≤ Real.log (2:ℝ) :=
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  have hExponent :
      (j:ℝ)*(Module.finrank ℝ V:ℝ)*Real.log 2 ≤
        (j:ℝ)*(N:ℝ)*Real.log 2 := by
    have hRankReal : (Module.finrank ℝ V:ℝ) ≤ (N:ℝ) :=
      Nat.cast_le.mpr hRank
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hRankReal (Nat.cast_nonneg _)) hlog
  have hExp := Real.exp_le_exp.mpr hExponent
  calc
    (S.card : ℝ) ≤
      (5:ℝ)^Module.finrank ℝ V *
        Real.exp ((j:ℝ)*(Module.finrank ℝ V:ℝ)*Real.log 2) := hExact
    _ ≤ (5:ℝ)^N * Real.exp ((j:ℝ)*(N:ℝ)*Real.log 2) := by
      exact mul_le_mul hPow hExp (Real.exp_pos _).le
        (pow_nonneg (by norm_num) _)

end ArithCoh.Faltings.Calculus
