import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Continuity of a field homomorphism from a unit-ball bound and a contracting uniformizer

`K`, `L` are arbitrary normed fields (no completeness, local compactness or ultrametric
hypothesis), `f : K →+* L`, and `pi : K` with `0 < ‖pi‖ < 1`, `‖f pi‖ < 1`, and
`‖x‖ ≤ 1 → ‖f x‖ ≤ 1`.  No isometry or linear norm bound is assumed.

* `norm_map_le_pow` : `‖x‖ ≤ ‖pi‖ ^ n → ‖f x‖ ≤ ‖f pi‖ ^ n`.
* `continuous_of_unitBall_bound` : `Continuous f`, via the source basis
  `Metric.nhds_basis_closedBall_pow` at radii `‖pi‖ ^ n` and the target basis at radii
  `‖f pi‖ ^ n`.
* `uniformContinuous_of_unitBall_bound` : `UniformContinuous f`, from the same core
  `continuousAt_zero_of_unitBall_bound`.
-/



noncomputable section

namespace GateAKernels.UnitBallContinuity

variable {K L : Type*} [NormedField K] [NormedField L]

/-- `f pi ≠ 0`, from injectivity of a ring hom out of a field and `0 < ‖pi‖`. -/
theorem map_ne_zero_of_norm_pos (f : K →+* L) {pi : K} (hpi0 : 0 < ‖pi‖) : f pi ≠ 0 := by
  have hpi : pi ≠ 0 := norm_pos_iff.mp hpi0
  intro h
  exact hpi (f.injective (by rw [h, map_zero]))

/-- `0 < ‖f pi‖`. -/
theorem norm_map_pos (f : K →+* L) {pi : K} (hpi0 : 0 < ‖pi‖) : 0 < ‖f pi‖ :=
  norm_pos_iff.mpr (map_ne_zero_of_norm_pos f hpi0)

/-- **Item 1.** Power bounds transfer: `‖x‖ ≤ ‖pi‖^n → ‖f x‖ ≤ ‖f pi‖^n`, by writing
`x = (x / pi^n) * pi^n`, applying the unit-ball bound to `x / pi^n`, and multiplicativity. -/
theorem norm_map_le_pow (f : K →+* L) {pi : K}
    (hB : ∀ x : K, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) (hpi0 : 0 < ‖pi‖)
    (n : ℕ) (x : K) (hx : ‖x‖ ≤ ‖pi‖ ^ n) : ‖f x‖ ≤ ‖f pi‖ ^ n := by
  have hpi : pi ≠ 0 := norm_pos_iff.mp hpi0
  have hpn : pi ^ n ≠ 0 := pow_ne_zero n hpi
  have hpn' : 0 < ‖pi‖ ^ n := pow_pos hpi0 n
  have hdecomp : x = (x / pi ^ n) * pi ^ n := by field_simp
  have hq : ‖x / pi ^ n‖ ≤ 1 := by
    rw [norm_div, norm_pow, div_le_one hpn']
    exact hx
  have hfq := hB _ hq
  calc ‖f x‖ = ‖f (x / pi ^ n)‖ * ‖f pi‖ ^ n := by
        conv_lhs => rw [hdecomp]
        rw [map_mul, norm_mul, map_pow, norm_pow]
    _ ≤ 1 * ‖f pi‖ ^ n := by gcongr
    _ = ‖f pi‖ ^ n := one_mul _

/-- **Core of item 2.** Continuity of `f` at `0`, using the source basis of closed balls of
radii `‖pi‖ ^ n` and the target basis of closed balls of radii `‖f pi‖ ^ n`
(both instances of `Metric.nhds_basis_closedBall_pow`). -/
theorem continuousAt_zero_of_unitBall_bound (f : K →+* L) {pi : K}
    (hB : ∀ x : K, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) (hpi0 : 0 < ‖pi‖) (hpi1 : ‖pi‖ < 1)
    (hfpi1 : ‖f pi‖ < 1) : ContinuousAt f 0 := by
  have hsrc := Metric.nhds_basis_closedBall_pow (x := (0 : K)) hpi0 hpi1
  have htgt := Metric.nhds_basis_closedBall_pow (x := (0 : L)) (norm_map_pos f hpi0) hfpi1
  rw [ContinuousAt, map_zero, hsrc.tendsto_iff htgt]
  intro n _
  refine ⟨n, trivial, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  exact norm_map_le_pow f hB hpi0 n x hx

/-- **Item 2.** `f` is continuous for the norm topologies. -/
theorem continuous_of_unitBall_bound (f : K →+* L) {pi : K}
    (hB : ∀ x : K, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) (hpi0 : 0 < ‖pi‖) (hpi1 : ‖pi‖ < 1)
    (hfpi1 : ‖f pi‖ < 1) : Continuous f :=
  continuous_of_continuousAt_zero f (continuousAt_zero_of_unitBall_bound f hB hpi0 hpi1 hfpi1)

/-- **Item 3.** `f` is uniformly continuous, from the same core and additivity. -/
theorem uniformContinuous_of_unitBall_bound (f : K →+* L) {pi : K}
    (hB : ∀ x : K, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) (hpi0 : 0 < ‖pi‖) (hpi1 : ‖pi‖ < 1)
    (hfpi1 : ‖f pi‖ < 1) : UniformContinuous f :=
  uniformContinuous_of_continuousAt_zero f
    (continuousAt_zero_of_unitBall_bound f hB hpi0 hpi1 hfpi1)

end GateAKernels.UnitBallContinuity
