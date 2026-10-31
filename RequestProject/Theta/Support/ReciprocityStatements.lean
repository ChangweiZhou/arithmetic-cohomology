module

public import RequestProject.Theta.Support.ReciprocityResidue
public import RequestProject.Theta.Surface.ChainJacobian

/-!
# Reciprocity toolkit, layer 3: periods of meromorphic differentials and the reciprocity targets

* `MeroDiff.chainIntegral η C = Σ_k ∫₀¹ γ_k′ · η_{i_k}(γ_k)`: the integral of a meromorphic
  differential along a chart chain (meaningful when the chain avoids the poles,
  `MeroDiff.AvoidsPoles`); for a holomorphic form it is `chartChainIntegral`
  (`chainIntegral_ofHolForm`, `rfl`).
* **`res_neg_of_poles_pair`** (from R1): a differential with poles exactly at `p ≠ q` has
  `res q = −res p`.
* The reciprocity laws R2, R3 as precise `Prop`s on a non-degenerate chain marking, in the
  normalisation of `FixedBPeriodData.bilinearCoupling` (third-kind residues `±1/(2πi)`, so
  that a small loop around a pole contributes `±1`, and no `2πi` appears in the coupling):
  - `ThirdKindReciprocity m` (R2): `[(∫_{B_k} η)_k] = AJ(p) − AJ(q)` in `Jac Ω` for every
    third-kind `η` with residues `±1/(2πi)` at `p, q` and zero A-periods (the class modulo
    `ℤ^κ + Ωℤ^κ` is the honest statement: moving `B_k` across `p` or `q` shifts the period
    by `±1`, changing the path `q → p` shifts `∫ ω` by a lattice vector);
  - `SecondKindReciprocity m` (R3): `∫_{B_k} η = 2πi · ω_k(c_w)` (canonical chart at `w`) for
    every second-kind `η` with principal part `(z − c_w)⁻²` and zero A-periods.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory
open scoped Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta.Reciprocity

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Theta

universe u w

variable {M : Type u} [TopologicalSpace M] [T2Space M] {S : FiniteHolAtlas M}

namespace MeroDiff

/-- The integral of the chart coefficients of `η` along a chart chain. -/
def chainIntegral (η : MeroDiff S) {n : ℕ} (C : ChartChain S n) : ℂ :=
  ∑ k, ∫ t in (0 : ℝ)..1, deriv (C.curve k) t * η.coeff (C.index k) (C.curve k t)

/-- The chain avoids the poles of `η`. -/
def AvoidsPoles (η : MeroDiff S) {n : ℕ} (C : ChartChain S n) : Prop :=
  ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (S.chart (C.index k)).symm (C.curve k t) ∉ η.poles

/-- For a holomorphic form the chain integral is the usual one. -/
theorem chainIntegral_ofHolForm (f : holForms S) {n : ℕ} (C : ChartChain S n) :
    (ofHolForm f).chainIntegral C = chartChainIntegral S C f := rfl

open scoped Classical in
/-- **Consequence of R1**: with exactly two poles `p ≠ q`, `res q = −res p`. -/
theorem res_neg_of_poles_pair [CompactSpace M] (η : MeroDiff S) {p q : M} (hpq : p ≠ q)
    (hP : η.poles = {p, q}) : η.res q = -η.res p := by
  have h := sum_res_eq_zero η
  rw [hP, Finset.sum_pair hpq] at h
  linear_combination h

end MeroDiff

variable {κ : Type w} [Fintype κ] [DecidableEq κ]

open scoped Classical in
/-- **(R2) First/third-kind reciprocity**, normalisation of `FixedBPeriodData.bilinearCoupling`:
for a third-kind differential with residues `1/(2πi)` at `p` and `−1/(2πi)` at `q`, whose
A-periods vanish along marking loops avoiding the poles, the B-period vector is a lift of
`AJ(p) − AJ(q)`. -/
def ThirdKindReciprocity [CompactSpace M] [PreconnectedSpace M]
    (m : NondegChainMarking S κ) : Prop :=
  ∀ (η : MeroDiff S) (p q : M), p ≠ q → η.poles = {p, q} → (∀ x, η.dbl x = 0) →
    η.res p = (2 * Real.pi * I)⁻¹ → η.res q = -(2 * Real.pi * I)⁻¹ →
    (∀ k, η.AvoidsPoles (m.a k).chain ∧ η.AvoidsPoles (m.b k).chain) →
    (∀ k, η.chainIntegral (m.a k).chain = 0) →
    Jac.mk m.periodMatrix (fun k => η.chainIntegral (m.b k).chain) = m.abelJacobi q p

open scoped Classical in
/-- **(R3) First/second-kind reciprocity**: for a second-kind differential with principal part
`(z − c_w)⁻²` in the canonical chart at `w` and zero A-periods,
`∫_{B_k} η = 2πi · ω_k(c_w)`. -/
def SecondKindReciprocity [CompactSpace M] (m : NondegChainMarking S κ) : Prop :=
  ∀ (η : MeroDiff S) (w : M), η.poles = {w} → η.res w = 0 → η.dbl w = 1 →
    (∀ k, η.AvoidsPoles (m.a k).chain ∧ η.AvoidsPoles (m.b k).chain) →
    (∀ k, η.chainIntegral (m.a k).chain = 0) →
    ∀ k, η.chainIntegral (m.b k).chain =
      2 * Real.pi * I * (m.normalizedBasis k).1 (atlasChartIdx S w) (ctr S w)

end ArithCoh.Theta.Reciprocity
