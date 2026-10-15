module

public import RequestProject.Faltings.Calculus.HodgeCorollaries
public import RequestProject.Faltings.Calculus.VolumeBound
public import RequestProject.Faltings.Calculus.DetCohomologyUnique

/-!
# Faltings "Calculus on Arithmetic Surfaces" — formal track assembly

Theorem map (proved vs named):
- Thm 1 (det of cohomology, i/ii/iii): existence named (`FaltingsTheorem1`);
  **uniqueness up to common scalar proved** (`detSystem_unique`).
- Thm 2 (volume bound `d(ε)`): existence named (`FaltingsTheorem2`);
  **monotonicity + eventual smallness proved** (`volume_bound_mono`,
  `volume_eventually_lt_one`).
- Thm 3 (arithmetic Riemann–Roch): change-laws named (`RRData`);
  **deduction by generator induction proved** (`arithmetic_riemann_roch`,
  `rr_base`).
- Thm 4 (Hodge index): a) Zariski named (`ZariskiInput`); **b) proved**
  (`hodge_b`, via `nsd_sum_of_orthogonal`); c) Néron–Tate named
  (`HodgeCNamed`); d) signature named (`HodgeSignatureData`); e) named
  (`HodgeEData`); **torsion corollary proved** (`hodge_torsion`).
- Bilinear algebra: `CalcPairing` lemmas; `ArakelovSetup` degree/`eulerCharRR`;
  `MetrizedBundle` ops; `AdmissibleTheory` closure.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

variable {X : ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable (S : ArakelovSetup X Div)
variable {dd : DetData Div}

/-- The named analytic/geometric inputs for Theorems 1–4, bundled.
    Everything else in this track is proved from these. -/
public structure CalculusInputs (rg : RRGenerators Div) where
  thm1 : FaltingsTheorem1 S dd
  thm2 : FaltingsTheorem2 S
  rr : RRData S rg
  zariski : ∀ fd : FibreData Div, ZariskiInput S.toCalcPairing fd

end ArithCoh.Faltings.Calculus.Formal
