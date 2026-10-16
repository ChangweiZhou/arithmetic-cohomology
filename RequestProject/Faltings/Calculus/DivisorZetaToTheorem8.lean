module

public import RequestProject.Faltings.Calculus.ZetaFunctions_Lemma2
public import RequestProject.Faltings.Calculus.DivisorZetaGlobalPole
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Bridge: the original divisor-orbit series → Theorem 8's analytic package

Faltings 1984, §8, pp. 420–424.

## The gap this closes

`Theorem8` (in `ZetaFunctions_Lemma2.lean`) packages an *abstract*
`ZetaSeries` together with an *assumed* `ZetaAnalytic` (absolute
convergence past `s₀`, plus the pole with positive residue). The 52
`DivisorZeta*` modules develop the actual analysis — the unit-orbit
Epstein comparison from genuine Dirichlet units
(`DivisorZetaActualUnitEpstein`), the lattice theta = Epstein Mellin
identity from Mathlib (`DivisorZetaActualLatticeMellin`), the exact
Epstein pole coefficient (`DivisorZetaMellinPoleCoefficient`), the
regular tail construction (`DivisorZetaActualEpsteinRegularTail`),
and the Tannery global-pole argument (`DivisorZetaGlobalPole`,
`DivisorZetaGlobalPoleFromPacking`) — but no file identifies the
original divisor-orbit series
  `t(L, d, s) = Σ_D exp(-s·(L, D))`
over positive finite Arakelov divisors `D` of degree `d`
(modulo the `-2`-curves), nor feeds it into `ZetaAnalytic`.

This module is that bridge:

1. `divisorOrbitSeries`: the **concrete** `ZetaSeries`. The index type
   is the subtype of effective, nonzero divisors of degree `d`; the
   weight is `w(D) = (L, D)`, strictly positive by `ZetaSetup.pair_pos`.
   This *is* Faltings's `t(L, d, s)` summation data (the `-2`-curve
   quotient is recorded in the class map, see below).
2. `ZetaEpsteinBridge`: the **explicit analytic hypotheses**. The
   divisor series is a sum over divisor classes (`Class`; in the
   paper: the `(D₀, E)` pairs of p. 421, with `-2`-equivalent divisors
   in the same class); each class contributes a real Dirichlet series
   `classSeries c` (the unit-orbit Epstein sum) with residue
   `residue c`, uniformly dominated by `envelope`. Every hypothesis
   has precise mathematical content — none is `True`.
3. `bridge_complex_summable`: **proved**. Complex absolute convergence
   for `Re(s) > s₀` from real summability, via the exact modulus
   identity `‖exp(-s·w)‖ = exp(-Re(s)·w)`.
4. `bridge_zetaAnalytic`: **proved**. The `ZetaAnalytic` package for
   the concrete divisor-orbit series. Convergence is (3); the pole
   with positive residue is *derived* from
   `divisorZeta_global_positive_residue_of_classwise` (Tannery's
   theorem), transported along the class reindexing — not assumed.
5. `bridge_theorem8`: **proved**. The full `Theorem8` structure on the
   concrete series. Feeding this into `RequestProject/Faltings/
   Theorem8Zeta.lean` yields every `faltings_theorem8_*` conclusion
   for the original series.

## What remains analytic (named, never proved here)

- `hClassLimit` (per-class simple pole): the fixed-class Epstein pole.
  The Mellin side is developed (`DivisorZetaMellinPoleCoefficient`,
  `DivisorZetaActualEpsteinRegularTail`); what is missing is the theta
  functional equation for the *original* non-diagonal `H⁰` lattice and
  holomorphic tail regularity at the critical exponent.
- `hEnvelope` / `hUniform` (Tannery domination): *derivable* from
  `global_positive_divisor_pole_of_uniform_section_packing`
  (`DivisorZetaGlobalPoleFromPacking`) given dyadic shell/packing data;
  stated here in the exact form that theorem discharges.
- `tsum_eq` (class reindexing): the divisor/unit-orbit correspondence
  and the class-summation geometry of p. 421 (the decomposition
  `D = D₀ + E + Σ_v λ_v F_v + C + (f)`).
- `real_summable`: follows from the Epstein majorant
  (`arithmeticUnitOrbit_Epstein_term_of_Green` in
  `DivisorZetaActualUnitEpstein`) plus lattice summability
  (`fixedClassSectionLattice_summable` in `DivisorZetaFixedClassLattice`).

## Theorem 9

Theorem 9(a)/(b) are assembled in `ZetaFunctions.lean`
(`theorem9a`, `theorem9b`, `covering_numerical`): the density
conclusions and the numerical contradiction are proved; the
larger-domain vanishing and the covering domination are the named
inputs. They take an arbitrary `ZetaAnalytic`, so they apply to
`bridge_zetaAnalytic` directly.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

open Filter Topology
open scoped BigOperators

variable (X : Formal.ArithmeticSurface)
variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]
variable (Z : ZetaSetup X Div)

/-- Faltings §8, p. 420: the original divisor-orbit Dirichlet series
    `t(L, d, s) = Σ_D exp(-s·(L, D))`.

    The index type is the subtype of effective (`Z.Eff`), nonzero
    divisors of degree `d`; the weight is the Arakelov pairing
    `w(D) = (L, D)`, strictly positive by `ZetaSetup.pair_pos`.
    Divisors differing by `-2`-curves have the same weight (since
    `(L, F_v) = 0`) and are identified in the class map of the bridge
    below, following the paper's "modulo the `-2`-curves". -/
@[expose]
public def divisorOrbitSeries (d : ℝ) : ZetaSeries where
  idx := { D : Div // Z.Eff D ∧ Z.deg D = d ∧ D ≠ 0 }
  w := fun D => Z.pair Z.L D.val
  w_pos := fun D => Z.pair_pos D.val D.property.1 D.property.2.2

/-- The weight of the divisor-orbit series is the Arakelov pairing
    with `L`, by definition. -/
public theorem divisorOrbitSeries_weight (d : ℝ)
    (D : (divisorOrbitSeries X Div Z d).idx) :
    (divisorOrbitSeries X Div Z d).w D = Z.pair Z.L D.val :=
  rfl

/-- Analytic bridge data: the divisor-orbit series as a sum over
    divisor classes with Epstein poles.

    In Faltings's p. 421 argument, `Class` is the set of pairs
    `(D₀, E)` (a fixed divisor class mod `-2`-curves and the vertical
    part); `classSeries c` is the unit-orbit sum
    `Σ_{[f]} exp(-s·(L, (f)))` over
    `f ∈ Γ(X_K, 𝒪(D₀+E)) / K*`; `residue c` is its Epstein residue;
    `envelope` is the summable Tannery majorant built from the
    negative-definite `(E, E)` quadratic estimate of p. 422. -/
public structure ZetaEpsteinBridge (d s₀ : ℝ) where
  Class : Type
  classSeries : Class → ℝ → ℝ
  residue : Class → ℝ
  envelope : Class → ℝ
  /-- Class reindexing (p. 421): for real `t > s₀`, the divisor tsum
      is the sum over classes of the class series. This is the
      divisor/unit-orbit correspondence plus the class-summation
      geometry `D = D₀ + E + Σ_v λ_v F_v + C + (f)`. -/
  tsum_eq : ∀ t : ℝ, s₀ < t →
    (∑' i, Complex.exp (-((t : ℂ) * (divisorOrbitSeries X Div Z d).w i))).re
      = ∑' c, classSeries c t
  /-- Real absolute convergence past `s₀`: from the Epstein majorant
      (`arithmeticUnitOrbit_Epstein_term_of_Green`) and lattice
      summability (`fixedClassSectionLattice_summable`). -/
  real_summable : ∀ σ : ℝ, s₀ < σ →
    Summable fun i => Real.exp (-(σ * (divisorOrbitSeries X Div Z d).w i))
  /-- Tannery inputs for the global pole (see
      `divisorZeta_global_positive_residue_of_classwise`). -/
  hEnvelope : Summable envelope
  /-- Per-class simple pole: the fixed-class Epstein zeta pole, via
      the Mellin machinery (`DivisorZetaMellinPoleCoefficient`,
      `DivisorZetaActualEpsteinRegularTail`). -/
  hClassLimit : ∀ c : Class,
    Tendsto (fun s : ℝ => (s - s₀) * classSeries c s)
      (𝓝[>] s₀) (𝓝 (residue c))
  /-- Uniform Tannery domination: derivable from
      `global_positive_divisor_pole_of_uniform_section_packing`. -/
  hUniform : ∀ᶠ s : ℝ in 𝓝[>] s₀,
    ∀ c : Class, ‖(s - s₀) * classSeries c s‖ ≤ envelope c
  hResidueNonneg : ∀ c, 0 ≤ residue c
  hResidueLe : ∀ c, residue c ≤ envelope c
  /-- At least one class has strictly positive residue (the class
      attaining the abscissa `s₀`). -/
  hOnePositive : ∃ c, 0 < residue c

/-- Complex absolute convergence of the divisor-orbit series from real
    summability, via the exact exponential-modulus identity
    `‖exp(-s·w)‖ = exp(-Re(s)·w)`. Proved, not assumed. -/
public theorem bridge_complex_summable (d σ : ℝ)
    (h : Summable fun i : (divisorOrbitSeries X Div Z d).idx =>
      Real.exp (-(σ * (divisorOrbitSeries X Div Z d).w i)))
    (s : ℂ) (hs : s.re = σ) :
    Summable fun i : (divisorOrbitSeries X Div Z d).idx =>
      Complex.exp (-(s * (divisorOrbitSeries X Div Z d).w i)) := by
  classical
  have hModulus : ∀ i : (divisorOrbitSeries X Div Z d).idx,
      ‖Complex.exp (-(s * ((divisorOrbitSeries X Div Z d).w i : ℂ)))‖
        = Real.exp (-(σ * (divisorOrbitSeries X Div Z d).w i)) := by
    intro i
    simp only [Complex.norm_exp, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hs]
  apply Summable.of_norm
  have hFun : (fun i : (divisorOrbitSeries X Div Z d).idx =>
        ‖Complex.exp (-(s * ((divisorOrbitSeries X Div Z d).w i : ℂ)))‖)
      = (fun i : (divisorOrbitSeries X Div Z d).idx =>
        Real.exp (-(σ * (divisorOrbitSeries X Div Z d).w i))) :=
    funext hModulus
  rw [hFun]
  exact h

/-- The bridge **proves** the analytic package for the original
    divisor-orbit series.

    Convergence is `bridge_complex_summable`. The pole with positive
    residue is derived from `divisorZeta_global_positive_residue_of_classwise`
    (Tannery dominated convergence for series): the classwise poles
    assemble to a global pole whose residue is the sum of the class
    residues, positive because one class residue is positive. The
    class reindexing `tsum_eq` transports this to the divisor tsum. -/
public def bridge_zetaAnalytic (d s₀ : ℝ)
    (B : ZetaEpsteinBridge X Div Z d s₀) :
    ZetaAnalytic (divisorOrbitSeries X Div Z d) where
  s₀ := s₀
  conv := fun s hs =>
    bridge_complex_summable X Div Z d s.re (B.real_summable s.re hs) s rfl
  pole := by
    obtain ⟨hlim, hpos⟩ := divisorZeta_global_positive_residue_of_classwise
      B.classSeries B.residue B.envelope s₀
      B.hEnvelope B.hClassLimit B.hUniform
      B.hResidueNonneg B.hResidueLe B.hOnePositive
    refine ⟨∑' c, B.residue c, hpos, ?_⟩
    have heq : (fun t : ℝ => (t - s₀) *
          (∑' i, Complex.exp (-(((t : ℂ)) *
            (divisorOrbitSeries X Div Z d).w i))).re)
        =ᶠ[𝓝[>] s₀]
        (fun s : ℝ => (s - s₀) * ∑' c, B.classSeries c s) := by
      have hmem : Set.Ioi s₀ ∈ 𝓝[>] s₀ := self_mem_nhdsWithin
      filter_upwards [hmem] with t ht
      rw [B.tsum_eq t ht]
    exact hlim.congr' heq.symm

/-- The bridge **proves** the full Theorem 8 package for the original
    divisor-orbit series.

    The abscissa formula `s₀ = (1/r)·sup{dim H⁰}` and its `d ≥ 2g`
    specialization are the geometric identifications of §8 (the
    dimension count feeding the Epstein rank); they are stated here
    with precise content. Feeding the resulting `Theorem8` into
    `RequestProject/Faltings/Theorem8Zeta.lean` yields all of
    `faltings_theorem8_convergence`, `faltings_theorem8_zeta_eq_tsum`,
    `faltings_theorem8_positive_residue`, `faltings_theorem8_residue_limit`,
    `faltings_theorem8_abscissa`, `faltings_theorem8_abscissa_large`,
    and `faltings_theorem8_corollary` for the original series. -/
public def bridge_theorem8 (d s₀ : ℝ) (hd : 0 ≤ d)
    (B : ZetaEpsteinBridge X Div Z d s₀)
    (h0dim : Div → ℝ)
    (hs₀_eq : s₀ = (1 / Z.r) *
      sSup { n : ℝ | ∃ D, Z.Eff D ∧ Z.deg D = d ∧ n = h0dim D })
    (hs₀_large : 2 * (X.genus : ℝ) ≤ d →
      s₀ = (d + 1 - X.genus) / Z.r) :
    Theorem8 X Div Z where
  d := d
  d_nonneg := hd
  series := divisorOrbitSeries X Div Z d
  h0dim := h0dim
  s₀ := s₀
  s₀_eq := hs₀_eq
  s₀_large := hs₀_large
  analytic := bridge_zetaAnalytic X Div Z d s₀ B
  hs₀ := rfl

end ArithCoh.Faltings.Calculus
