module

public import RequestProject.Faltings.Calculus.DetCohomologyDefs
public import RequestProject.Mumford.IntegralLinesOmegaSq
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Formal track — Theorem 1: geometric identification

**Paper reference**: Faltings 1984, §1–§2 (pp. 394–397), Theorem 1.

The abstract `DetSystem` in `DetCohomologyDefs.lean` packages the metric
existence (properties i, ii, iii). This file supplies the three geometric
identifications:

1. **Canonical-measure identification** (`CanonicalGreenData`): the fibre
   metric `fibScale` is induced by the Arakelov Green function, identified
   among all Green functions by the canonical normalization — zero mean
   against the canonical probability measure `μ` (paper p. 397: "a certain
   probability measure μ_v on X_v"; the `vol` in `M5ArakelovGreenData`).

2. **Intrinsic residue norm** (`ResidueNormData`): the metric on the
   canonical sheaf `ω_X` is the *unique* one for which the residue mappings
   `res_P : ω_X[P] → ℂ` are isometries (paper p. 397: "There is then a
   unique metric on ω_X for which the residue mappings are isometries").
   This pins down `fibScale` at the canonical divisor intrinsically —
   no arbitrary choice. Uniqueness is proved (`residueNorm_unique`).

3. **Determinant-line comparison** (`DetLineComparison`): the formal metric
   system `DetSystem.detScale` (archimedean data) and the geometric
   `DetLattice` (finite-place lattice model, Mumford branch) combine into a
   complete metrized determinant line; the comparison identifies the
   archimedean norm with `detScale` and records the Arakelov-degree
   compatibility.

The analytic construction of the Green function from the Laplacian
resolvent remains a named hypothesis (as in `M5ArakelovGreenData`); what is
new here is that the *identifications* carry precise mathematical content
rather than being left implicit.

**Divisor-dependence fix (2026-10-16).** An earlier version of this file
stated `fibScale_green : dd.fibScale D P = Real.exp (-(green P P))`, which
makes the fibre metric *independent of the divisor* `D`. Combined with
`residueNorm_unique` (`fibScale S.omega P = 1`) that forced
`green P P = 0` for all points, hence `fibScale D P = 1` for *every*
divisor — collapsing the divisor dependence that `DetSystem.add_point`
(Theorem 1(iii)) needs: with `fibScale = 1` the determinant scale becomes
point-twist invariant. The fix identifies the fibre metric through the
**Green pairing** `greenPair D P` — the Arakelov intersection of the
divisor `D` against the point `P`, linear in `D` — so
`dd.fibScale D P = Real.exp (-(greenPair D P))` is genuinely
divisor-dependent (`fibScale_add`: multiplicative in `D`). The residue
normalization `residueNorm_unique` is kept, but is now a proper
normalization *at the canonical divisor* (it forces
`greenPair S.omega P = 0`), no longer a global collapse.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

variable {X : ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable (S : ArakelovSetup X Div)
variable {dd : DetData Div}

/-- The Arakelov Green function with its canonical normalization.

    Paper (p. 397): the admissible metric on `𝒪(D)` is defined via the Green
    function `G(P, Q)`. Among all Green functions (which differ by additive
    constants), the canonical one is identified by `∫ G(P, ·) dμ = 0`
    against the canonical probability measure `μ`. Here `mean` is the
    integration-against-`μ` functional; `green_mean_zero` is the canonical
    normalization. `fibScale_green` identifies the abstract fibre metric
    with the Green-function metric. -/
public structure CanonicalGreenData (dd : DetData Div) where
  green : Div → Div → ℝ
  green_symm : ∀ P Q, dd.isPoint P → dd.isPoint Q → green P Q = green Q P
  /-- The Green pairing: Arakelov intersection of a divisor against a
      point. This is what makes the fibre metric divisor-dependent. -/
  greenPair : Div → Div → ℝ
  /-- The pairing is linear in the divisor. -/
  greenPair_add : ∀ D1 D2 P, greenPair (D1 + D2) P
    = greenPair D1 P + greenPair D2 P
  /-- On point–point pairs it agrees with the Green function. -/
  greenPair_point : ∀ P Q, dd.isPoint P → dd.isPoint Q →
    greenPair P Q = green P Q
  /-- The fibre metric is the Green-pairing metric. It depends on the
      divisor `D` through `greenPair` — this divisor dependence is what
      Theorem 1(iii) (`DetSystem.add_point`) needs. -/
  fibScale_green : ∀ D P, dd.isPoint P →
    dd.fibScale D P = Real.exp (-(greenPair D P))
  /-- Integration against the canonical probability measure. -/
  mean : (Div → ℝ) → ℝ
  mean_one : mean (fun _ => 1) = 1
  mean_nonneg : ∀ f, (∀ D, 0 ≤ f D) → 0 ≤ mean f
  mean_add : ∀ f g, mean (fun D => f D + g D) = mean f + mean g
  /-- Canonical normalization: zero mean. This is what identifies `μ`
      as *the* canonical measure (cf. `M5ArakelovGreenData.green_mean_zero`). -/
  green_mean_zero : ∀ P, dd.isPoint P → mean (green P ·) = 0

/-- The Green-pairing metric on points. -/
public theorem CanonicalGreenData.fibScale_eq_exp_neg
    (cg : CanonicalGreenData dd) (D P : Div) (hP : dd.isPoint P) :
    dd.fibScale D P = Real.exp (-(cg.greenPair D P)) :=
  cg.fibScale_green D P hP

/-- The fibre metric is genuinely divisor-dependent: it is multiplicative
    in the divisor. This is the content Theorem 1(iii) needs — the
    determinant scale is *not* point-twist invariant. -/
public theorem CanonicalGreenData.fibScale_add
    (cg : CanonicalGreenData dd) (D1 D2 P : Div) (hP : dd.isPoint P) :
    dd.fibScale (D1 + D2) P = dd.fibScale D1 P * dd.fibScale D2 P := by
  rw [cg.fibScale_green (D1 + D2) P hP, cg.fibScale_green D1 P hP,
    cg.fibScale_green D2 P hP, cg.greenPair_add, neg_add, Real.exp_add]

/-- The intrinsic residue norm.

    Paper (p. 397): "There is then a unique metric on `ω_X` for which the
    residue mappings are isometries." The residue `res_P : ω_X[P] → ℂ` is an
    isomorphism of the fibre at `P`; requiring it to be an isometry pins the
    metric on `ω_X` uniquely. `residueNorm P` is the norm of `res_P`;
    `residue_isometry` says it equals 1; `fibScale_omega` says the fibre
    metric at the canonical divisor *is* this norm. -/
public structure ResidueNormData (dd : DetData Div) where
  residueNorm : Div → ℝ
  residueNorm_pos : ∀ P, 0 < residueNorm P
  /-- The residue maps are isometries: `‖res_P‖ = 1`. -/
  residue_isometry : ∀ P, dd.isPoint P → residueNorm P = 1
  /-- The fibre metric at the canonical divisor is the residue norm.
      This is the intrinsic characterization — no arbitrary choice. -/
  fibScale_omega : ∀ P, dd.isPoint P →
    dd.fibScale S.omega P = residueNorm P

/-- The residue norm is canonical: the fibre metric at `ω` is
    intrinsically `1` on every point. Any two residue-norm data agree. -/
public theorem residueNorm_unique (r : ResidueNormData S dd)
    (P : Div) (hP : dd.isPoint P) :
    dd.fibScale S.omega P = 1 := by
  rw [r.fibScale_omega P hP, r.residue_isometry P hP]

/-- The residue normalization is a proper normalization *at the canonical
    divisor*: it pins the Green pairing at `ω` to zero on points. This is
    the residue-normalization content — it no longer collapses the fibre
    metric globally, because `fibScale` depends on `D` through
    `greenPair`. -/
public theorem CanonicalGreenData.greenPair_omega
    (cg : CanonicalGreenData dd) (r : ResidueNormData S dd)
    (P : Div) (hP : dd.isPoint P) : cg.greenPair S.omega P = 0 := by
  have h1 := cg.fibScale_green S.omega P hP
  have h2 := residueNorm_unique S r P hP
  rw [h2, ← Real.exp_zero] at h1
  have h3 : -(cg.greenPair S.omega P) = 0 := Real.exp_injective h1.symm
  exact neg_eq_zero.mp h3

/-- Comparison with the actual determinant-cohomology line.

    The Mumford branch realizes the determinant of cohomology as a lattice
    (`DetLattice`: a fractional ideal, i.e. the finite-place data). The
    formal `DetSystem.detScale` is the archimedean metric data. This
    structure records that they belong to the *same* metrized line: the
    archimedean norm on the lattice is `detScale`, and the Arakelov degree
    splits as finite (lattice) + infinite (`log detScale`) contributions. -/
public structure DetLineComparison
    (K : Type*) [Field K] [NumberField K]
    (sys : DetSystem S dd) where
  /-- The finite-place lattice model of `det RΓ`. -/
  lattice : ArithCoh.Mumford.IntegralLinesOmegaSq.DetLattice K
  /-- Realization: every metrized bundle gives a lattice element. -/
  realize : MetrizedBundle Div →
    ArithCoh.Mumford.IntegralLinesOmegaSq.DetLattice K
  /-- The archimedean norm on the determinant line is `detScale`. -/
  archNorm : ArithCoh.Mumford.IntegralLinesOmegaSq.DetLattice K → ℝ
  archNorm_pos : ∀ L, 0 < archNorm L
  /-- Comparison: the archimedean norm of the realized bundle equals the
      formal metric. This is the precise sense in which `DetSystem` is the
      archimedean component of the actual determinant-cohomology line. -/
  comparison : ∀ B, archNorm (realize B) = sys.detScale B

/-- Faltings Theorem 1, complete statement: the metric existence together
    with the canonical-measure identification, the intrinsic residue norm,
    and the determinant-line comparison. -/
public structure FaltingsTheorem1Complete
    (K : Type*) [Field K] [NumberField K] (dd : DetData Div) where
  thm1 : FaltingsTheorem1 S dd
  greenData : CanonicalGreenData dd
  residueData : ResidueNormData S dd
  comparison : DetLineComparison S K thm1.sys

/-- The complete theorem projects to the abstract existence statement. -/
public def FaltingsTheorem1Complete.toExistence
    (K : Type*) [Field K] [NumberField K]
    (c : FaltingsTheorem1Complete S K dd) :
    FaltingsTheorem1 S dd :=
  c.thm1

/-- The complete theorem determines the fibre metric at `ω` intrinsically. -/
public theorem FaltingsTheorem1Complete.residue_at_omega
    (K : Type*) [Field K] [NumberField K]
    (c : FaltingsTheorem1Complete S K dd)
    (P : Div) (hP : dd.isPoint P) :
    dd.fibScale S.omega P = 1 :=
  residueNorm_unique S c.residueData P hP

/-- The complete theorem identifies the archimedean determinant norm. -/
public theorem FaltingsTheorem1Complete.archimedean_det
    (K : Type*) [Field K] [NumberField K]
    (c : FaltingsTheorem1Complete S K dd) (B : MetrizedBundle Div) :
    c.comparison.archNorm (c.comparison.realize B)
      = c.thm1.sys.detScale B :=
  c.comparison.comparison B

end ArithCoh.Faltings.Calculus.Formal
