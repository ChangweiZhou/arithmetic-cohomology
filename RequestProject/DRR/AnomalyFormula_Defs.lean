module

public import RequestProject.Archimedean.M5DeltaDefect
public import RequestProject.Archimedean.QuillenHeatZeta_Lemma5
public import RequestProject.Archimedean.QuillenHeatZeta_Lemma6

/-!
# Gap-4 assembly — definitions: the exact missing analytic inputs

This module pins down, as precise named hypotheses, the analytic inputs
that the Bott–Chern anomaly formula and the normalization formulas need.
Each is stated in its exact mathematical form with its literature
reference; nothing is faked. The companion files prove everything that
follows formally from them.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open ArithCoh.Archimedean

namespace ArithCoh.DRR.Isometry

/-! ## 1. The Bott–Chern anomaly formula (named) -/

/-- The Bismut–Gillet–Soulé anomaly formula, as the exact missing input.

For the determinant line of cohomology with the Quillen metric varying
from the L² metric, Bismut–Gillet–Soulé (Invent. Math. 1988, Thm 1.27;
arithmetic version Gillet–Soulé) prove that the Quillen norm changes by
`exp(−B̃/2)`, where `B̃ = ∫_X \tilde{Td}(T_{X/S}; h, h') ∧ \tilde{ch}(E; h, h')`
is the Bott–Chern secondary integral for the metric variation. In our
formalism the Quillen metric is `quillenMetrizedLine l2 logT` (L² scaled
by `exp(−logT)`); the formula's content is the identification
`2·logT = B̃`, i.e. the formal torsion parameter IS half the secondary
integral. The integral's construction via Bott–Chern forms is the analytic
content, hence named. -/
structure BGSAnomalyInput (l2 : M5MetrizedLine) (logT : ℝ) where
  /-- The Bott–Chern secondary integral for the L² → Quillen variation. -/
  secondaryIntegral : ℝ
  /-- The BGS anomaly formula: `2·logT` is the secondary integral. -/
  bgs_formula : 2 * logT = secondaryIntegral

/-! ## 2. Jorgenson's torsion evaluation (named) -/

/-- Jorgenson's evaluation of the analytic torsion (named).

Jorgenson (2019, Thm 1.2 / the Deligne-constant paper): for the
determinant of cohomology of a compact Riemann surface of genus `g`
with the Quillen metric, the analytic torsion satisfies `−logT = a(g)`,
Deligne's constant. The spectral computation (heat-trace → zeta
regularization → the explicit `a(g)` value) is analytic content, hence
named. Stated against `WentworthConstants` so it plugs directly into
`NormalizationConstants.ofWentworth`. -/
structure JorgensonTorsionEvaluation (C : WentworthConstants) (logT : ℝ) where
  /-- Jorgenson's evaluation: `−logT = a(g)`. -/
  torsion_eq : -logT = C.wc_ag

/-! ## 3. Faltings' δ identification (named) -/

/-- Decision A's `m5DeltaF` IS Faltings' δ-invariant (named).

The roadmap's decision A defines `δF` as the archimedean norm defect of
the integral Mumford isomorphism (L² on λ¹², Arakelov on the Deligne
pairing side). That this equals Faltings' analytic δ-invariant
(Faltings 1984; Moret-Bailly 1989) is a single named input. -/
structure FaltingsDeltaIdentification
    (lam12 target : M5MetrizedLine) (μ : ℂ) where
  /-- The archimedean norm defect of the Mumford isomorphism. -/
  faltingsDelta : ℝ
  /-- Identification: decision-A δF is Faltings' δ. -/
  delta_eq : m5DeltaF lam12 target μ = faltingsDelta

/-! ## 4. The Faltings-correction identification (named, frontier #4) -/

/-- Frontier #4 in exact form (named).

The defect of `id : Arakelov → Faltings` on the right-hand side is
Wentworth's bosonization constant `c_g` plus the pinned `4·log(2π)`
normalization shift. This is exactly the bridge modules'
`FaltingsMetricComparison`; the Arakelov Green-function analysis is not
in Faltings' paper and not in our modules, hence named. The bridge
modules prove this identification is SHARP: it forces the paper's
explicit boundary criterion (`identification_forces_bounded`) and the
shift is unique (`shift_unique`). -/
structure FaltingsCorrectionIdentification
    (rhsArakelov rhsFaltings : M5MetrizedLine) (c_g : ℝ) where
  /-- The identification: defect = `c_g + 4·log(2π)`. -/
  correction_eq :
    m5NormDefect rhsArakelov rhsFaltings 1
      = c_g + 4 * Real.log (2 * Real.pi)

end ArithCoh.DRR.Isometry
