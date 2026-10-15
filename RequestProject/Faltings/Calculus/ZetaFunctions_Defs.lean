module

public import RequestProject.Faltings.Calculus.ArakelovSetup

/-!
# Faltings "Calculus on Arithmetic Surfaces" §8 — Zeta-functions: setup

§8 (pp. 420–424). `X` is a semi-stable regular curve of genus `g` over
`B = Spec R` (`R = O_K`). `L` is an Arakelov divisor with `(L, D) > 0` for
every effective (= positive) divisor `D`; the irreducible components of
fibres perpendicular to `L` are the `-2`-curves. `r = deg L > 0`
(hence `g > 1`).

The zeta-function, introduced by Arakelov ([A3]) for smooth `X`:
  `ζ(L, d, s) = Σ exp(-s·(L, D))`
over all positive finite Arakelov divisors `D` of degree `d`, modulo the
`-2`-curves; `s ∈ ℂ`. The summation data is formalized abstractly here;
the analytic package lives in `ZetaFunctions_Analytic`.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

variable (X : Formal.ArithmeticSurface)
variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]

/-- §8 setup: the Arakelov package plus the divisor `L` with `(L, D) > 0`
    for effective `D`, `r = deg L > 0`, and `g > 1`. `Eff` marks the
    effective (positive) divisors. -/
public structure ZetaSetup extends Formal.ArakelovSetup X Div where
  L : Div
  r_pos : 0 < deg L
  Eff : Div → Prop
  eff_add : ∀ D₁ D₂, Eff D₁ → Eff D₂ → Eff (D₁ + D₂)
  eff_deg_nonneg : ∀ D, Eff D → 0 ≤ deg D
  pair_pos : ∀ D, Eff D → D ≠ 0 → 0 < pair L D
  genus_gt_one : 1 < X.genus

variable (Z : ZetaSetup X Div)

/-- `r = deg L`, the degree of the polarizing divisor. -/
@[expose] public def ZetaSetup.r : ℝ := Z.deg Z.L

public theorem ZetaSetup.r_pos' : 0 < Z.r := Z.r_pos

/-- Abstract Dirichlet-series data. In §8 the index type is
    {positive finite Arakelov divisors of degree `d`} / (`-2`-curves)
    and the weight is `w(D) = (L, D) > 0`. -/
public structure ZetaSeries where
  idx : Type
  w : idx → ℝ
  w_pos : ∀ i, 0 < w i

end ArithCoh.Faltings.Calculus
