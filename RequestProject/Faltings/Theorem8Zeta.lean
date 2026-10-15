import RequestProject.Faltings.Calculus.ZetaFunctions_Lemma2
import RequestProject.Faltings.Calculus.ZetaFunctions_Reduction

/-!
# Faltings 1984, Theorem 8 (§8): Zeta-function convergence and pole

**THEOREM 8.** The sum
  `t(L, d, s) = Σ exp(-s·(L,D))`
over all positive finite Arakelov divisors `D` of degree `d`
(modulo the `-2`-curves) converges absolutely for
  `Re(s) > s₀ = (1/r)·sup{dim_K Γ(X_K, 𝒪(D)) : deg D = d}`,
and the limit `lim_{s→s₀⁺} (s - s₀)·t(L,d,s)` exists and is positive.

**COROLLARY.** If `d ≥ 2g`, the divisors of degree `d` which are sums of
two positive-degree divisors have Dirichlet density zero.

## Formalization status

The theorem is formalized as the `Theorem8` structure in
`Calculus/ZetaFunctions_Lemma2.lean`:
- `series : ZetaSeries` — the abstract Dirichlet series `Σ exp(-s·wᵢ)`
  with `wᵢ = (L, D) > 0`
- `s₀` with `s₀_eq` — the abscissa `(1/r)·sup{dim H⁰}`
- `s₀_large` — for `d ≥ 2g`, `s₀ = (d+1-g)/r` (Riemann-Roch)
- `analytic : ZetaAnalytic series` — absolute convergence for
  `Re(s) > s₀` plus the pole with positive residue
- `residue_pos'` — the residue is positive

The hard analysis (lattice-sum estimates, Epstein zeta, meromorphic
continuation) is recorded as named hypotheses inside `ZetaAnalytic`,
following the repo's "reverse" pattern: assume the analytic package,
prove the formal consequences.

## References
- Faltings 1984, §8, pp. 420–424
- Arakelov [A3] (original definition of the sum)
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings

open ArithCoh.Faltings.Calculus
open Filter Topology

variable (X : Formal.ArithmeticSurface)
variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]
variable {Z : ZetaSetup X Div}

/-- **Faltings 1984, Theorem 8 (absolute convergence).**
    The zeta series `t(L,d,s)` is summable for `Re(s) > s₀`. -/
theorem faltings_theorem8_convergence
    (T : Theorem8 X Div Z) (s : ℂ) (h : T.s₀ < s.re) :
    Summable fun i => Complex.exp (-(s * (T.series.w i))) :=
  Theorem8.zeta_summable X Div T s h

/-- **Faltings 1984, Theorem 8 (the zeta function).**
    Past the abscissa, `ZetaAnalytic.zeta` unfolds to the actual series. -/
theorem faltings_theorem8_zeta_eq_tsum
    (T : Theorem8 X Div Z) (s : ℂ) (h : T.s₀ < s.re) :
    T.analytic.zeta s = ∑' i, Complex.exp (-(s * (T.series.w i))) :=
  Theorem8.zeta_unfold X Div T s h

/-- **Faltings 1984, Theorem 8 (positive residue).**
    `lim_{t↓s₀} (t - s₀)·t(L,d,t) = c > 0`. -/
theorem faltings_theorem8_positive_residue
    (T : Theorem8 X Div Z) :
    0 < T.analytic.residue :=
  T.residue_pos'

/-- **Faltings 1984, Theorem 8 (residue limit).**
    The renormalized zeta converges to the residue at `s₀`. -/
theorem faltings_theorem8_residue_limit
    (T : Theorem8 X Div Z) :
    Tendsto
      (fun t : ℝ => (t - T.analytic.s₀) *
        (∑' i, Complex.exp (-(((t : ℂ)) * (T.series.w i)))).re)
      (nhdsWithin T.analytic.s₀ (Set.Ioi T.analytic.s₀))
      (nhds T.analytic.residue) :=
  T.analytic.residue_lim

/-- **Faltings 1984, Theorem 8 (abscissa formula).**
    `s₀ = (1/r)·sup{dim_K H⁰(X_K, 𝒪(D)) : deg D = d}`. -/
theorem faltings_theorem8_abscissa
    (T : Theorem8 X Div Z) :
    T.s₀ = (1 / Z.r) *
      sSup { n : ℝ | ∃ D, Z.Eff D ∧ Z.deg D = T.d ∧ n = T.h0dim D } :=
  T.s₀_eq

/-- **Faltings 1984, Theorem 8 (large-degree abscissa).**
    For `d ≥ 2g`, Riemann-Roch gives `s₀ = (d+1-g)/r`. -/
theorem faltings_theorem8_abscissa_large
    (T : Theorem8 X Div Z) (h : 2 * (X.genus : ℝ) ≤ T.d) :
    T.s₀ = (T.d + 1 - X.genus) / Z.r :=
  Theorem8.s₀_specialization X Div T h

/-- **Corollary to Theorem 8 (formal part).**
    Reducible divisors (sums of two positive-degree divisors) have
    Dirichlet density zero for `d ≥ 2g`. -/
theorem faltings_theorem8_corollary
    (T : Theorem8 X Div Z) (R : ReducibleSub X Div T) :
    R.sub.density = 0 :=
  R.density_zero'

end ArithCoh.Faltings
