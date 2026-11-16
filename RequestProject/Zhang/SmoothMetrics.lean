import RequestProject.Zhang.AdditiveDeductions

/-!
# Zhang (1992), §§1, 7: smooth metrics as admissible metrics twisted by `e^{f}`

Zhang works with hermitian line bundles whose metrics are smooth (more
generally continuous and semipositive), while Faltings's pairing on the
Deligne branch (`faltingsModuliPairing`, built from `actualRRIntersection`)
is defined on Arakelov divisors with *admissible* metrics: at each infinite
place `w` the curvature of `O(D)` is `deg(D_K) · μ_w` for a fixed smooth area
density `μ_w`. Every smooth metric on `O(D)` is the admissible one times
`e^{-f_w}` for a smooth real function `f_w` on `X_w`. So a smooth hermitian
line bundle is a pair

  `(D, f) = (Arakelov divisor, (f_w)_{w | ∞})`,

and the intersection pairing extends bilinearly by Faltings's rules for
`O(f)` (`O` with `‖1‖_w = e^{-f_w}`):

  `(D, f)·(E, g) = D·E + Σ_w ε_w (deg E · ⨍ f_w dμ_w + deg D · ⨍ g_w dμ_w
                                    + ∫ f_w dd^c g_w)`.

Here `ε_w ∈ {1, 2}` is the place multiplicity and `∫ f dd^c g = -κ E_w(f, g)`
with `E_w(f, g) = Re ∫ ⟨∂̄f, ∂̄g⟩` the Dirichlet energy and `κ > 0` the
normalization constant of `dd^c` against `E_w`.

This module is the *algebra* of that extension, for an arbitrary
`AdditiveIntersection` on a divisor group `D`, an additive degree, and per
place an abelian group `V w` of smooth functions with an additive average
`avg w` and a symmetric biadditive nonnegative energy `energy w`
(`SmoothFibreCalculus`). We prove

* `smoothPairing` is an `AdditiveIntersection` (symmetry and biadditivity);
* `smoothPairing_const_eq_fibre`: a constant twist `f_w ≡ c_w` is the same as
  adding the fibre divisor `Σ c_w F_w` — the extension is compatible with
  Faltings's infinite fibres;
* **Theorem 7.1 for smooth metrics** (`smooth_selfIntersection_le`,
  `smooth_hodge_index`, `smooth_hodge_index_eq_zero_iff`): if `deg D = 0`
  then `(D, f)² = D² - κ Σ_w ε_w E_w(f_w, f_w) ≤ D²`, so Faltings's Hodge
  index `D² ≤ 0` gives `(D, f)² ≤ 0`, with equality iff `D² = 0` and every
  energy `E_w(f_w, f_w)` vanishes.

The instance on the actual complex fibres (`V w` = global smooth scalars on
`X_w(ℂ)`, `E_w` = the literal `∂̄`-energy) is `SmoothMetricsFibre.lean`.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Zhang

open ArithCoh.Faltings

/-- **Per-place calculus of smooth functions.** At each place `w` an
abelian group `V w` of smooth functions with an additive mean `avg w` (the
average `⨍ f dμ_w` against the admissible area density) and a symmetric
biadditive nonnegative Dirichlet energy `energy w`, together with the
constants `const w c` (mean `c`, energy `0`). This is data with proved
laws; the actual instance constructs it on the complex fibres. -/
structure SmoothFibreCalculus {ι : Type*} (V : ι → Type*) [∀ w, AddCommGroup (V w)] where
  avg : ∀ w, V w →+ ℝ
  energy : ∀ w, V w → V w → ℝ
  energy_add_right : ∀ w f g h, energy w f (g + h) = energy w f g + energy w f h
  energy_symm : ∀ w f g, energy w f g = energy w g f
  energy_self_nonneg : ∀ w f, 0 ≤ energy w f f
  const : ∀ w, ℝ →+ V w
  avg_const : ∀ w c, avg w (const w c) = c
  energy_const : ∀ w c g, energy w (const w c) g = 0

namespace SmoothFibreCalculus

variable {ι : Type*} {V : ι → Type*} [∀ w, AddCommGroup (V w)] (S : SmoothFibreCalculus V)

theorem energy_add_left (w : ι) (f g h : V w) :
    S.energy w (f + g) h = S.energy w f h + S.energy w g h := by
  rw [S.energy_symm, S.energy_add_right, S.energy_symm w h f, S.energy_symm w h g]

end SmoothFibreCalculus

variable {D : Type*} [AddCommGroup D] {ι : Type*} [Fintype ι]
  {V : ι → Type*} [∀ w, AddCommGroup (V w)]

/-- A **smooth hermitian line bundle** in Zhang's sense, presented as an
admissible Arakelov divisor together with a smooth twist `f_w` at each
infinite place (the metric is the admissible one times `e^{-f_w}`). -/
abbrev SmoothArakelovDivisor (D : Type*) (V : ι → Type*) := D × (∀ w, V w)

variable (I : AdditiveIntersection D) (deg : D →+ ℝ) (ε : ι → ℝ) (κ : ℝ)
  (S : SmoothFibreCalculus V)

/-- The extended pairing
`(D, f)·(E, g) = D·E + Σ_w ε_w (deg E ⨍ f_w + deg D ⨍ g_w - κ E_w(f_w, g_w))`. -/
def smoothPair (x y : SmoothArakelovDivisor D V) : ℝ :=
  I.pair x.1 y.1 + ∑ w, ε w * (deg y.1 * S.avg w (x.2 w) + deg x.1 * S.avg w (y.2 w) -
    κ * S.energy w (x.2 w) (y.2 w))

theorem smoothPair_add_right (x y z : SmoothArakelovDivisor D V) :
    smoothPair I deg ε κ S x (y + z) = smoothPair I deg ε κ S x y + smoothPair I deg ε κ S x z := by
  unfold smoothPair
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, I.add_right, map_add,
    S.energy_add_right]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

theorem smoothPair_symm (x y : SmoothArakelovDivisor D V) :
    smoothPair I deg ε κ S x y = smoothPair I deg ε κ S y x := by
  unfold smoothPair
  rw [I.symm]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [S.energy_symm]
  ring

/-- **The smooth intersection pairing** is a symmetric biadditive pairing on
smooth hermitian line bundles. -/
def smoothPairing : AdditiveIntersection (SmoothArakelovDivisor D V) where
  pair := smoothPair I deg ε κ S
  add_right := smoothPair_add_right I deg ε κ S
  symm := smoothPair_symm I deg ε κ S

/-- The admissible bundles embed isometrically (`f = 0`). -/
theorem smoothPairing_admissible (x y : D) :
    (smoothPairing I deg ε κ S).pair (x, 0) (y, 0) = I.pair x y := by
  change smoothPair I deg ε κ S (x, 0) (y, 0) = _
  unfold smoothPair
  simp only [Pi.zero_apply, map_zero, mul_zero, add_zero]
  have : ∀ w, S.energy w 0 0 = 0 := fun w => by
    have h := S.energy_add_right w 0 0 0
    rw [add_zero] at h
    linarith
  simp [this]

/-- **Compatibility with Faltings's infinite fibres.** Let `inc` send real
fibre coefficients `c` to the fibre divisor `Σ c_w F_w`, with
`deg (inc c) = 0` and `x·inc c = deg x · Σ_w ε_w c_w` (Faltings's fibre
rule; for `arakelovInfinityExtension` this is
`arakelovInfinityExtension_pair_fibre`). Then twisting by the constants
`f_w ≡ c_w` is the same as adding `inc c`. -/
theorem smoothPairing_const_eq_fibre (inc : (ι → ℝ) →+ D)
    (hdeg : ∀ c, deg (inc c) = 0)
    (hfib : ∀ x c, I.pair x (inc c) = deg x * ∑ w, ε w * c w)
    (x : D) (c : ι → ℝ) (y : SmoothArakelovDivisor D V) :
    (smoothPairing I deg ε κ S).pair (x, fun w => S.const w (c w)) y =
      (smoothPairing I deg ε κ S).pair (x + inc c, 0) y := by
  change smoothPair I deg ε κ S _ _ = smoothPair I deg ε κ S _ _
  unfold smoothPair
  simp only [S.avg_const, S.energy_const, Pi.zero_apply, map_zero, map_add, hdeg,
    add_zero, I.add_left, mul_zero, sub_zero]
  rw [I.symm (inc c), hfib, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  have h0 : S.energy w 0 (y.2 w) = 0 := by
    have h := S.energy_add_left w 0 0 (y.2 w)
    rw [add_zero] at h
    linarith
  rw [h0]
  ring

/-- **The self-intersection of a smooth twist.**
`(D, f)² = D² + Σ_w ε_w (2 deg D ⨍ f_w - κ E_w(f_w, f_w))`. -/
theorem smoothPairing_self (x : SmoothArakelovDivisor D V) :
    (smoothPairing I deg ε κ S).pair x x =
      I.pair x.1 x.1 + ∑ w, ε w * (2 * deg x.1 * S.avg w (x.2 w) - κ * S.energy w (x.2 w) (x.2 w)) := by
  change smoothPair I deg ε κ S x x = _
  unfold smoothPair
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

/-- **Zhang, Theorem 7.1 for smooth metrics, the energy inequality.** If
`deg D = 0`, `ε_w ≥ 0` and `κ ≥ 0` then `(D, f)² ≤ D²`, the defect being
`κ Σ_w ε_w E_w(f_w, f_w) ≥ 0` (the `∫ |∇f|²` term). -/
theorem smooth_selfIntersection_le (hε : ∀ w, 0 ≤ ε w) (hκ : 0 ≤ κ)
    (x : SmoothArakelovDivisor D V) (hdeg : deg x.1 = 0) :
    (smoothPairing I deg ε κ S).pair x x =
        I.pair x.1 x.1 - κ * ∑ w, ε w * S.energy w (x.2 w) (x.2 w) ∧
      (smoothPairing I deg ε κ S).pair x x ≤ I.pair x.1 x.1 := by
  have hself := smoothPairing_self I deg ε κ S x
  rw [hdeg] at hself
  have heq : (smoothPairing I deg ε κ S).pair x x =
      I.pair x.1 x.1 - κ * ∑ w, ε w * S.energy w (x.2 w) (x.2 w) := by
    rw [hself, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have : 0 ≤ κ * ∑ w, ε w * S.energy w (x.2 w) (x.2 w) :=
    mul_nonneg hκ (Finset.sum_nonneg fun w _ => mul_nonneg (hε w) (S.energy_self_nonneg w _))
  linarith

/-- **Zhang, Theorem 7.1 for smooth metrics, sign.** Faltings's Hodge index
(`hHodge`: `D² ≤ 0` whenever `deg D = 0`) extends to smooth metrics. -/
theorem smooth_hodge_index (hε : ∀ w, 0 ≤ ε w) (hκ : 0 ≤ κ)
    (hHodge : ∀ x : D, deg x = 0 → I.pair x x ≤ 0)
    (x : SmoothArakelovDivisor D V) (hdeg : deg x.1 = 0) :
    (smoothPairing I deg ε κ S).pair x x ≤ 0 :=
  ((smooth_selfIntersection_le I deg ε κ S hε hκ x hdeg).2).trans (hHodge x.1 hdeg)

/-- **Zhang, Theorem 7.1 for smooth metrics, equality.** With `ε_w > 0`,
`κ > 0` and Faltings's Hodge index, `(D, f)² = 0` iff `D² = 0` and every
twist `f_w` has zero energy (on a connected fibre: `f_w` is constant). -/
theorem smooth_hodge_index_eq_zero_iff (hε : ∀ w, 0 < ε w) (hκ : 0 < κ)
    (hHodge : ∀ x : D, deg x = 0 → I.pair x x ≤ 0)
    (x : SmoothArakelovDivisor D V) (hdeg : deg x.1 = 0) :
    (smoothPairing I deg ε κ S).pair x x = 0 ↔
      I.pair x.1 x.1 = 0 ∧ ∀ w, S.energy w (x.2 w) (x.2 w) = 0 := by
  obtain ⟨heq, -⟩ := smooth_selfIntersection_le I deg ε κ S (fun w => (hε w).le) hκ.le x hdeg
  have hD := hHodge x.1 hdeg
  have hterm : ∀ w, 0 ≤ ε w * S.energy w (x.2 w) (x.2 w) := fun w =>
    mul_nonneg (hε w).le (S.energy_self_nonneg w _)
  have hsum : 0 ≤ ∑ w, ε w * S.energy w (x.2 w) (x.2 w) := Finset.sum_nonneg fun w _ => hterm w
  rw [heq]
  constructor
  · intro h0
    have hs0 : ∑ w, ε w * S.energy w (x.2 w) (x.2 w) = 0 := by
      have : κ * ∑ w, ε w * S.energy w (x.2 w) (x.2 w) ≤ 0 := by nlinarith
      have h2 := mul_nonneg hκ.le hsum
      have : κ * ∑ w, ε w * S.energy w (x.2 w) (x.2 w) = 0 := le_antisymm this h2
      exact (mul_eq_zero.mp this).resolve_left hκ.ne'
    refine ⟨by nlinarith [mul_nonneg hκ.le hsum], fun w => ?_⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hterm w).mp hs0 w (Finset.mem_univ w)
    exact (mul_eq_zero.mp this).resolve_left (hε w).ne'
  · rintro ⟨h1, h2⟩
    rw [h1, Finset.sum_eq_zero fun w _ => by rw [h2 w, mul_zero]]
    ring

end ArithCoh.Zhang
