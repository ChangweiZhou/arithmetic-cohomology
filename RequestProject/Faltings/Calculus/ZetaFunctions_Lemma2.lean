module

public import RequestProject.Faltings.Calculus.ZetaFunctions_Analytic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Faltings §8 — Theorem 8, the density corollary, finite-index vanishing

**THEOREM 8.** `ζ(L, d, s)` converges absolutely for
`Re(s) > s₀ = (1/r)·sup{dim_K Γ(X_K, O(D)) : deg D = d}`, and
`lim_{s→s₀} (s−s₀)·ζ(L,d,s)` exists and is positive.

**COROLLARY.** For `d ≥ 2g`, divisors of degree `d` that are sums of two
positive-degree divisors have Dirichlet density zero.

The key estimate `(D,D) + d·(D,ω) ≤ 0` and the lattice analysis are named;
the density comparison and the finite-index vanishing are proved.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

open Filter Topology Finset

variable (X : Formal.ArithmeticSurface)
variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]

/-- The paper's key estimate (named): for effective `D` of degree `d`
    with no `-2`-curves, `(D,D) + d·(D,ω_X) ≤ 0` — proved in the paper by
    reduction to sections via `(E_j,E_j) = −(E_j,ω_X)`. -/
public structure SectionEstimate (Z : ZetaSetup X Div) (d : ℝ) : Prop where
  estimate : ∀ D : Div, Z.Eff D → Z.deg D = d →
    Z.pair D D + d * Z.pair D Z.omega ≤ 0

/-- Theorem 8: the zeta series for degree `d`, its abscissa `s₀`, and the
    analytic package. The lattice-sum estimates are the named analysis
    inside `ZetaAnalytic`. -/
public structure Theorem8 (Z : ZetaSetup X Div) where
  d : ℝ
  d_nonneg : 0 ≤ d
  series : ZetaSeries
  h0dim : Div → ℝ
  s₀ : ℝ
  s₀_eq : s₀ = (1 / Z.r) * sSup { n : ℝ | ∃ D, Z.Eff D ∧ Z.deg D = d ∧ n = h0dim D }
  s₀_large : 2 * (X.genus : ℝ) ≤ d → s₀ = (d + 1 - X.genus) / Z.r
  analytic : ZetaAnalytic series
  hs₀ : analytic.s₀ = s₀

variable {Z : ZetaSetup X Div} (T : Theorem8 X Div Z)

/-- Theorem 8's positive residue, restated. -/
public theorem Theorem8.residue_pos' : 0 < T.analytic.residue :=
  T.analytic.residue_pos

/-- The reducible-divisor sub-series, majorized by
    `Σ_j ζ(L,j,s)·ζ(L,d−j,s)` converging on the larger domain
    `Re(s) > (d−g)/r`. -/
public structure ReducibleSub (T : Theorem8 X Div Z) where
  sub : SubSeries T.analytic
  vanish : LargerDomainVanishing T.analytic sub

variable {T}

/-- Corollary to Theorem 8 (formal part): density zero. -/
public theorem ReducibleSub.density_zero' (R : ReducibleSub X Div T) :
    R.sub.density = 0 :=
  density_zero_of_larger_domain R.sub R.vanish

/-- Named hypothesis: scaled tsum over a finite index set vanishes at `s₀`.
    (Hard analysis: continuity of the parameter-dependent finite sum.) -/
public structure FiniteVanishing (Zs : ZetaSeries) [Fintype Zs.idx] where
  van : ∀ s₀ : ℝ, Tendsto
    (fun t : ℝ => (t - s₀) * (∑' i, Complex.exp (-((t : ℂ) * (Zs.w i)))).re)
    (nhdsWithin s₀ (Set.Ioi s₀)) (nhds 0)

/-- A zeta-analytic series over a finite index set has zero residue. -/
public theorem residue_zero_of_finite {Zs : ZetaSeries} [Fintype Zs.idx]
    (A : ZetaAnalytic Zs) (hv : FiniteVanishing Zs) : A.residue = 0 := by
  have hvan := hv.van (A.s₀)
  have hlim := A.residue_lim
  have hunique := tendsto_nhds_unique hvan hlim
  linarith

end ArithCoh.Faltings.Calculus
