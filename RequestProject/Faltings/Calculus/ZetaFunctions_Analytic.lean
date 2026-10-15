module

public import RequestProject.Faltings.Calculus.ZetaFunctions_Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Faltings §8 — the analytic package for zeta series

Abscissa of absolute convergence, the zeta function, the pole at `s₀`
with positive residue (Theorem 8's conclusion), sub-series and Dirichlet
density. The lattice-sum estimates and meromorphic continuation proving
this for `ζ(L,d,s)` are the hard analysis, recorded as named hypotheses.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

open Filter Topology

variable {Zs : ZetaSeries}

/-- The analytic package for a zeta series: abscissa `s₀` of absolute
    convergence of `Σ exp(-s·wᵢ)`, and the pole at `s₀` with positive
    residue. -/
public structure ZetaAnalytic (Zs : ZetaSeries) where
  s₀ : ℝ
  conv : ∀ s : ℂ, s₀ < s.re → Summable fun i => Complex.exp (-(s * (Zs.w i)))
  pole : ∃ c : ℝ, 0 < c ∧ Tendsto (fun t : ℝ => (t - s₀) * (∑' i, Complex.exp (-(((t : ℂ)) * (Zs.w i)))).re)
      (nhdsWithin s₀ (Set.Ioi s₀)) (nhds c)

variable (A : ZetaAnalytic Zs)

/-- The zeta function as an actual function, via the named convergence. -/
@[expose] public def ZetaAnalytic.zeta (s : ℂ) : ℂ :=
  if _ : A.s₀ < s.re then ∑' i, Complex.exp (-(s * (Zs.w i))) else 0

/-- The residue at `s₀` extracted from the pole hypothesis. -/
@[expose] public def ZetaAnalytic.residue : ℝ := Classical.choose A.pole

public theorem ZetaAnalytic.residue_pos : 0 < A.residue :=
  (Classical.choose_spec A.pole).1

public theorem ZetaAnalytic.residue_lim :
    Tendsto (fun t : ℝ => (t - A.s₀) * (∑' i, Complex.exp (-(((t : ℂ)) * (Zs.w i)))).re)
      (nhdsWithin A.s₀ (Set.Ioi A.s₀)) (nhds A.residue) :=
  (Classical.choose_spec A.pole).2

/-- A sub-series (e.g. over reducible divisors), with its residue at `s₀`
    — `lim_{t↓s₀} (t-s₀)·ζ_sub(t)` — as a named real. In the paper's
    applications this limit exists because the sub-series converges on a
    strictly larger domain. -/
public structure SubSeries (A : ZetaAnalytic Zs) where
  zetaSub : ℂ → ℂ
  resSub : ℝ
  resSub_lim : Tendsto (fun t : ℝ => (t - A.s₀) * (zetaSub (t : ℂ)).re)
    (nhdsWithin A.s₀ (Set.Ioi A.s₀)) (nhds resSub)

variable {A}

/-- Dirichlet density of a sub-series: the ratio of residues at `s₀`.
    §8: "We can use this to define Dirichlet densities of sets of
    divisors D". -/
@[expose] public def SubSeries.density (S : @SubSeries Zs A) : ℝ :=
  S.resSub / A.residue

/-- A sub-series with zero residue has Dirichlet density zero: the formal
    engine of the Corollary to Theorem 8 and of Theorem 9. -/
public theorem SubSeries.density_zero (S : @SubSeries Zs A) (h : S.resSub = 0) :
    S.density = 0 := by
  unfold density; rw [h, zero_div]

/-- Named analytic lemma: a sub-series converging absolutely at `s₀`
    (a larger domain) has vanishing residue there — the paper's standing
    "partial sum converges in a larger domain than the whole sum". -/
public structure LargerDomainVanishing (A : ZetaAnalytic Zs) (S : @SubSeries Zs A) : Prop where
  vanishing : S.resSub = 0

public theorem density_zero_of_larger_domain (S : @SubSeries Zs A)
    (h : LargerDomainVanishing A S) : S.density = 0 :=
  S.density_zero h.vanishing

end ArithCoh.Faltings.Calculus
