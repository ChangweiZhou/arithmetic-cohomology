module

public import RequestProject.Faltings.Calculus.DetCohomologyDefs
public import RequestProject.Mumford.DetLatticeCore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Formal track: determinant and point-twisted residue interfaces

SOURCE-REVIEW CANDIDATE, NOT COMPILED (2026-10-17).

Faltings 1984, printed p.392 and the horizontal RR step on p.406, use
residue on `(omega tensor O(P))|P`, not on `omega|P`. Accordingly the
residue-normalized fibre below is `fibScale (S.omega + P) P`.
Multiplicativity gives the formal adjunction relation
`greenPair S.omega P + greenPair P P = 0`; neither summand is forced
individually to vanish.

This file contains CONDITIONAL scalar interfaces. `CanonicalGreenData`,
`ResidueNormData`, `DetLineComparison`, and `FaltingsTheorem1Complete`
are supplied data, not constructions from an arithmetic curve. In
particular, there is no actual residue map in `ResidueNormData` and no
proved analytic/integral determinant comparison in `DetLineComparison`.
Attaching the actual point-twisted residue isometry, its Green metric,
and the original determinant-insertion map remains independent work.
The local Green pairing at a self-intersection also needs its genuine
residue/frame realization; it is not an evaluation of a singular
unregularized Green function on the diagonal.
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

/-- Formal residue-normalization data for the point-TWISTED fibre.

    The geometric source should be the residue isomorphism
    `(omega tensor O(P))|P -> C`, with the tensor metric from omega and
    O(P). `residueNorm P` represents the norm of its inverse image of 1.
    The fields below do not construct that map or prove its isometry. -/
public structure ResidueNormData (dd : DetData Div) where
  residueNorm : Div → ℝ
  residueNorm_pos : ∀ P, 0 < residueNorm P
  /-- The residue-normalized vector has length one. -/
  residue_isometry : ∀ P, dd.isPoint P → residueNorm P = 1
  /-- The normalized vector belongs to `(omega tensor O(P))|P`. -/
  fibScale_omega_add_point : ∀ P, dd.isPoint P →
    dd.fibScale (S.omega + P) P = residueNorm P

/-- Projection of the supplied normalization on the correct twisted fibre.
This is not an existence or uniqueness theorem for actual metrics. -/
public theorem residueNorm_omega_add_point (r : ResidueNormData S dd)
    (P : Div) (hP : dd.isPoint P) :
    dd.fibScale (S.omega + P) P = 1 := by
  rw [r.fibScale_omega_add_point P hP, r.residue_isometry P hP]

/-- The two original-shape fibre factors are reciprocal, as required
by the residue trivialization of omega(P)|P. -/
public theorem CanonicalGreenData.fibScale_omega_mul_point
    (cg : CanonicalGreenData dd) (r : ResidueNormData S dd)
    (P : Div) (hP : dd.isPoint P) :
    dd.fibScale S.omega P * dd.fibScale P P = 1 := by
  rw [← cg.fibScale_add S.omega P P hP]
  exact residueNorm_omega_add_point S r P hP

/-- Only the pairing with the SUM omega+P is forced to vanish. -/
public theorem CanonicalGreenData.greenPair_omega_add_point
    (cg : CanonicalGreenData dd) (r : ResidueNormData S dd)
    (P : Div) (hP : dd.isPoint P) :
    cg.greenPair (S.omega + P) P = 0 := by
  have h1 := cg.fibScale_green (S.omega + P) P hP
  have h2 := residueNorm_omega_add_point S r P hP
  rw [h2, ← Real.exp_zero] at h1
  have h3 : -(cg.greenPair (S.omega + P) P) = 0 :=
    Real.exp_injective h1.symm
  exact neg_eq_zero.mp h3

/-- Formal additive adjunction: the canonical and self terms cancel.
Neither a zero canonical pairing nor a zero self-pairing is assumed. -/
public theorem CanonicalGreenData.greenPair_adjunction
    (cg : CanonicalGreenData dd) (r : ResidueNormData S dd)
    (P : Div) (hP : dd.isPoint P) :
    cg.greenPair S.omega P + cg.greenPair P P = 0 := by
  rw [← cg.greenPair_add]
  exact CanonicalGreenData.greenPair_omega_add_point S cg r P hP

/-- The form of adjunction needed by the horizontal RR increment. -/
public theorem CanonicalGreenData.greenPair_self_eq_neg_omega
    (cg : CanonicalGreenData dd) (r : ResidueNormData S dd)
    (P : Div) (hP : dd.isPoint P) :
    cg.greenPair P P = -cg.greenPair S.omega P := by
  have h := CanonicalGreenData.greenPair_adjunction S cg r P hP
  linarith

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

/-- Conditional package of the supplied formal interfaces. The historical
name is retained; no actual geometric constructor is supplied here. -/
public structure FaltingsTheorem1Complete
    (K : Type*) [Field K] [NumberField K] (dd : DetData Div) where
  thm1 : FaltingsTheorem1 S dd
  greenData : CanonicalGreenData dd
  residueData : ResidueNormData S dd
  comparison : DetLineComparison S K thm1.sys

/-- Project the supplied package to its abstract metric-system input. -/
public def FaltingsTheorem1Complete.toExistence
    (K : Type*) [Field K] [NumberField K]
    (c : FaltingsTheorem1Complete S K dd) :
    FaltingsTheorem1 S dd :=
  c.thm1

/-- The package projects to normalization on omega(P)|P, not omega|P. -/
public theorem FaltingsTheorem1Complete.residue_at_omega_add_point
    (K : Type*) [Field K] [NumberField K]
    (c : FaltingsTheorem1Complete S K dd)
    (P : Div) (hP : dd.isPoint P) :
    dd.fibScale (S.omega + P) P = 1 :=
  residueNorm_omega_add_point S c.residueData P hP

/-- Project the supplied determinant-norm comparison; this does not
construct the comparison for an actual geometric line. -/
public theorem FaltingsTheorem1Complete.archimedean_det
    (K : Type*) [Field K] [NumberField K]
    (c : FaltingsTheorem1Complete S K dd) (B : MetrizedBundle Div) :
    c.comparison.archNorm (c.comparison.realize B)
      = c.thm1.sys.detScale B :=
  c.comparison.comparison B

end ArithCoh.Faltings.Calculus.Formal
