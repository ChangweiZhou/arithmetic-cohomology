module

public import RequestProject.Faltings.Calculus.ResidueFieldScalars
public import RequestProject.Faltings.Calculus.DetCohomologyGeometric
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic

/-!
# The determinant of cohomology: realization and metric comparison
(Faltings 1984, §1, Theorem 1)

Constructs the **actual** determinant of cohomology `det RΓ` on the
vertical fibre and derives the determinant-line comparison identities from
the realization — replacing the assumed interface in `DetLineComparison`.

## What is proved

**§1. The actual determinant line** (`detH`, `detH_finrank_one`): for a line
bundle `M` on the vertical fibre `X_v`, the determinant of cohomology
`det RΓ(X_v, M) = (⋀^top H^0) ⊗ (⋀^top H^1)^*` over the actual residue field
`κ(v)` is a one-dimensional `κ(v)`-vector space. This uses item 2's
`FibreH01FinitenessHyp` (finite-dimensionality of `H^0`, `H^1`) together
with the proved vanishing `H^{≥2} = 0` (`fibre_H2plus_vanish`), so `RΓ` is
genuinely the two-term complex `H^0`, `H^1`.

**§2. Determinant-metric laws from the Green pairing** (proved): the
Green-pairing fibre metric `fibScale D P = exp(-greenPair D P)` satisfies
exactly the two laws characterizing a determinant metric —
multiplicativity in the divisor (`detMetric_twist_law`, from the proved
`fibScale_add`) and the residue normalization at `ω` (`detMetric_omega`,
from the proved `residueNorm_unique`). A determinant metric is uniquely
determined by the twist law plus its value at `0` (`detMetric_unique`,
proved by divisor induction with positivity-based cancellation).

**§3. The realization and the comparison theorem** (proved from the
realization): `DetRealizationData` packages the geometric inputs — the
integral model `realize : MetrizedBundle Div → DetLattice K` and the
archimedean (Quillen) norm `archNorm` satisfying the metric comparison
`norm_twist`. From this data, the comparison identity
`archNorm (realize B) = sys.detScale B` is a THEOREM
(`DetRealizationData.comparison`), proved via `detMetric_unique` and the
metric-scale laws — and `DetLineComparison` is rebuilt from the
realization with `comparison` proved (`toComparison`), no longer assumed.

## What remains hypothesized (explicit, named)

- `FibreH01FinitenessHyp` (item 2): finite-dimensionality of `H^0`/`H^1`
  over `κ(v)` — input to §1 (Grothendieck proper finiteness, not on branch).
- `DetRealizationData.realize` / `archNorm`: the integral model of
  `det RΓ` as a `DetLattice` and its archimedean norm. Building the lattice
  from the actual `detH` of §1 is the Grothendieck–Knudsen–Mumford
  determinant of cohomology over the integral base — not on the branch.
- `DetRealizationData.norm_twist`: **the metric comparison** — the actual
  (Quillen) norm on `det RΓ` twists by the Green-pairing fibre metric
  `fibScale` under point insertion (Faltings §1, Theorem 1(iii) for the
  actual metric). The analytic proof (Faltings §6; the branch's
  `quillenMetricActual`) is the named input; the Green-pairing side is
  proved (§2).
- `DetRealizationData.norm_scale`: metric scaling (Theorem 1(ii), analytic).
- The archimedean Mumford/Quillen isometry (Faltings §6) remains a named
  hypothesis elsewhere; it is not derived here.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.ClosedImmersion ArithCoh.Projective
open NumberField
open scoped TensorProduct

/-! ## §1. The actual determinant of cohomology -/

section ActualDet

variable {K : Type} [Field K] [NumberField K]

/-- The determinant line of a finite-dimensional vector space: the top
    exterior power. -/
abbrev topDet (κ : Type) [Field κ] (V : Type) [AddCommGroup V]
    [Module κ V] : Type :=
  ExteriorAlgebra.exteriorPower κ (Module.finrank κ V) V

/-- The determinant line is one-dimensional. From
    `exteriorPower.finrank_eq`: the `n`th exterior power has finrank
    `C(r, n)`; at `n = r` this is `1`. -/
theorem topDet_finrank_one (κ : Type) [Field κ] (V : Type) [AddCommGroup V]
    [Module κ V] [FiniteDimensional κ V] :
    Module.finrank κ (topDet κ V) = 1 := by
  show Module.finrank κ (ExteriorAlgebra.exteriorPower κ (Module.finrank κ V) V) = 1
  rw [exteriorPower.finrank_eq]
  exact Nat.choose_self _

/-- The actual determinant of cohomology on the vertical fibre:
    `det RΓ(X_v, M) = (det H^0) ⊗ (det H^1)^*` over the residue field
    `κ(v)`. Since `H^{≥2} = 0` (item 2, `fibre_H2plus_vanish`), these are
    all the cohomology groups: this is the full `det RΓ`. -/
abbrev detH (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (M : (C.f.fiber (verticalFibreBasePrime v)).Modules) : Type :=
  topDet (kappaV v) (HR (residueFieldAction C v) M 0) ⊗[kappaV v]
    Module.Dual (kappaV v)
      (topDet (kappaV v) (HR (residueFieldAction C v) M 1))

/-- The determinant of cohomology is a line: `finrank = 1` over `κ(v)`.
    From the `H^0`/`H^1` finite-dimensionality (`FibreH01FinitenessHyp`)
    via `finrank (A ⊗ B) = finrank A * finrank B` and duality. -/
theorem detH_finrank_one (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (M : (C.f.fiber (verticalFibreBasePrime v)).Modules)
    {𝔘 : FiniteAffineCover (C.f.fiber (verticalFibreBasePrime v))}
    (A : LineBundleAtlas M 𝔘)
    (h01 : FibreH01FinitenessHyp C v) :
    Module.finrank (kappaV v) (detH C v M) = 1 := by
  haveI := h01 M A 0 (by omega)
  haveI := h01 M A 1 (by omega)
  have h0 := topDet_finrank_one (kappaV v) (HR (residueFieldAction C v) M 0)
  have h1 := topDet_finrank_one (kappaV v) (HR (residueFieldAction C v) M 1)
  show Module.finrank (kappaV v)
    (topDet (kappaV v) (HR (residueFieldAction C v) M 0) ⊗[kappaV v]
      Module.Dual (kappaV v)
        (topDet (kappaV v) (HR (residueFieldAction C v) M 1))) = 1
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq, h0, h1]

end ActualDet

namespace Formal

variable {X : ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable (S : ArakelovSetup X Div)
variable (K : Type*) [Field K] [NumberField K]

/-! ## §2. Determinant-metric laws from the Green pairing -/

/-- The twist law for the Green-pairing determinant metric: the fibre
    metric is multiplicative in the divisor. This is the metric content of
    Theorem 1(iii) at the fibre level — the determinant norm picks up
    `fibScale D Q` under a point insertion. PROVED from the Green-pairing
    additivity (`CanonicalGreenData.fibScale_add`). -/
theorem detMetric_twist_law {dd : DetData Div} (cg : CanonicalGreenData dd)
    (D1 D2 P : Div) (hP : dd.isPoint P) :
    dd.fibScale (D1 + D2) P = dd.fibScale D1 P * dd.fibScale D2 P :=
  cg.fibScale_add D1 D2 P hP

/-- The residue normalization pins the determinant metric at `ω`:
    `fibScale ω P = 1` for every point `P`. PROVED from
    `residueNorm_unique` — the residue maps are isometries, so the Green
    pairing vanishes at the canonical divisor and the metric carries no
    residual ambiguity. -/
theorem detMetric_omega {dd : DetData Div} (r : ResidueNormData S dd) (P : Div)
    (hP : dd.isPoint P) :
    dd.fibScale S.omega P = 1 :=
  residueNorm_unique S r P hP

/-- Uniqueness of the determinant metric: two positive assignments on
    metrized bundles satisfying the point-twist law agree everywhere once
    they agree at `0`. Proved by divisor induction (`DivisorInduction`):
    the twist law propagates agreement across point insertions and
    removals, cancelling the positive `fibScale` factor. -/
theorem detMetric_unique {dd : DetData Div}
    (f g : MetrizedBundle Div → ℝ)
    (hf : ∀ D Q, dd.isPoint Q → f (MetrizedBundle.canonical D)
      = f (MetrizedBundle.canonical (D - Q)) * dd.fibScale D Q)
    (hg : ∀ D Q, dd.isPoint Q → g (MetrizedBundle.canonical D)
      = g (MetrizedBundle.canonical (D - Q)) * dd.fibScale D Q)
    (hfg : f (MetrizedBundle.canonical 0) = g (MetrizedBundle.canonical 0))
    (ind : DivisorInduction dd) :
    ∀ D : Div, f (MetrizedBundle.canonical D)
      = g (MetrizedBundle.canonical D) := by
  refine ind.induction (fun D => f (MetrizedBundle.canonical D)
    = g (MetrizedBundle.canonical D)) ?_ ?_ ?_
  · exact hfg
  · intro D Q ih hQ
    have e1 := hf (D + Q) Q hQ
    have e2 := hg (D + Q) Q hQ
    rw [add_sub_cancel_right] at e1 e2
    rw [e1, e2, ih]
  · intro D Q ih hQ
    have hpos : (0 : ℝ) < dd.fibScale D Q := dd.fibScale_pos D Q
    have e1 := hf D Q hQ
    have e2 := hg D Q hQ
    rw [ih] at e1
    exact mul_right_cancel₀ (ne_of_gt hpos) (e1.symm.trans e2)

/-! ## §3. The realization and the comparison theorem -/

/-- The determinant-line realization data.

    Packages the geometric inputs for the `det RΓ ↔ determinant-line`
    comparison:
    - `realize`: the integral model — every metrized bundle gives a
      determinant lattice (`DetLattice`, the finite-place data). Building
      this from the actual `detH` of §1 is the Grothendieck–Knudsen–Mumford
      determinant of cohomology over the integral base; not on the branch.
    - `archNorm`: the archimedean norm on the determinant line (the
      Quillen norm).
    - `norm_twist`: **the metric comparison** — the archimedean norm twists
      by the Green-pairing fibre metric under point insertion (Faltings §1,
      Theorem 1(iii) for the actual metric). The analytic proof (Faltings
      §6; the branch's `quillenMetricActual`) is the named input; the
      Green-pairing side is proved (§2).
    - `norm_scale`: metric scaling (Theorem 1(ii), analytic input).

    What is PROVED from this data is the comparison identity
    (`DetRealizationData.comparison` below): it is a theorem, not an
    assumed field as in `DetLineComparison`. -/
public structure DetRealizationData (dd : DetData Div) where
  realize : MetrizedBundle Div →
    ArithCoh.Mumford.IntegralLinesOmegaSq.DetLattice K
  archNorm : ArithCoh.Mumford.IntegralLinesOmegaSq.DetLattice K → ℝ
  archNorm_pos : ∀ L, 0 < archNorm L
  norm_twist : ∀ D Q, dd.isPoint Q →
    archNorm (realize (MetrizedBundle.canonical D))
      = archNorm (realize (MetrizedBundle.canonical (D - Q))) * dd.fibScale D Q
  norm_scale : ∀ B t, archNorm (realize (B.scale t))
      = Real.exp (S.eulerCharRR B.cls * t) * archNorm (realize B)

/-- The comparison identity, PROVED from the realization: the archimedean
    norm on the realized determinant line equals the formal `detScale`.
    This discharges `DetLineComparison.comparison` — it is a theorem, not
    an assumed field.

    Proof: by `detMetric_unique`, the two sides satisfy the same
    point-twist law (`norm_twist`, `DetSystem.add_point`) and agree at `0`
    (`hbase`), hence agree on all `canonical D`. A general bundle `B` is
    `(canonical B.cls).scale B.shift`, and the scale laws (`norm_scale`,
    `DetSystem.scale_twist`) extend the agreement. -/
public theorem DetRealizationData.comparison {dd : DetData Div}
    (R : DetRealizationData S K dd)
    (sys : DetSystem S dd) (ind : DivisorInduction dd)
    (hbase : R.archNorm (R.realize (MetrizedBundle.canonical 0))
      = sys.detScale (MetrizedBundle.canonical 0)) :
    ∀ B : MetrizedBundle Div, R.archNorm (R.realize B) = sys.detScale B := by
  have hcanon : ∀ D : Div, R.archNorm (R.realize (MetrizedBundle.canonical D))
      = sys.detScale (MetrizedBundle.canonical D) :=
    detMetric_unique (fun B => R.archNorm (R.realize B))
      (fun B => sys.detScale B) R.norm_twist
      (fun D Q hQ => sys.add_point D Q hQ) hbase ind
  intro B
  have hB : B = (MetrizedBundle.canonical B.cls).scale B.shift := by
    ext <;> simp [MetrizedBundle.canonical, MetrizedBundle.scale]
  rw [hB, R.norm_scale, sys.scale_twist, hcanon B.cls]

/-- `DetLineComparison` rebuilt from the realization: `realize` and
    `archNorm` are the geometric inputs; `comparison` is the PROVED theorem
    above — no longer an assumed field. -/
public def DetRealizationData.toComparison {dd : DetData Div}
    (R : DetRealizationData S K dd)
    (sys : DetSystem S dd) (ind : DivisorInduction dd)
    (hbase : R.archNorm (R.realize (MetrizedBundle.canonical 0))
      = sys.detScale (MetrizedBundle.canonical 0)) :
    DetLineComparison S K sys where
  lattice := R.realize (MetrizedBundle.canonical 0)
  realize := R.realize
  archNorm := R.archNorm
  archNorm_pos := R.archNorm_pos
  comparison := DetRealizationData.comparison S K R sys ind hbase

end Formal

end ArithCoh.Faltings.Calculus
