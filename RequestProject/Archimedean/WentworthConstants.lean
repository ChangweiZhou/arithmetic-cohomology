module

public import RequestProject.Archimedean.WentworthConstants_Defs
public import RequestProject.Archimedean.WentworthConstants_Identities
public import RequestProject.Archimedean.WentworthConstants_Bosonization

/-!
# Wentworth's bosonization constants — assembly (thin)

Re-exports the split lemma files:
- `WentworthConstants_Defs`: the constant definitions (`wC1`, `wC0`, `wCg`,
  `deligneA0`, `deligneAg`, `boseA0`, `jorgensonA0`, `gilletSouleA0`,
  `gilletSouleAg`, `epsGd`; `ζd : ℝ` = ζ'(−1) as section variable).
- `WentworthConstants_Identities`: the proved identities
  (`bose_a0_eq_c0_sub_c1`, `bose_a0_vs_jorgenson`, `jorgenson_neg_deligne`,
  `prop33_corrected`, `gillet_soule_reconciliation`, `epsGd_self`,
  `epsGd_succ`).
- `WentworthConstants_Bosonization`: `BosonizationData`, the named analytic
  hypotheses `bosonizationCgRelation` / `bosonizationAgIdentity`, and the
  proved `bosonization_log_form` / `faltings_delta_formula`.

Sources: Wentworth 2008 "Precise Constants in Bosonization Formulas I"
(Theorem 1.3, Remarks 1.5–1.6, (1.1)) and the addendum to the
Dolbeault-Laplacian gluing paper (Def. 3.2, Prop. 3.3, Remark 3.4, (19),
§2, §4).

## Import contract (for stream-deligne-constant — STABLE)

Import this module (or the finer-grained lemma files directly) and extend
the definitions; do not redefine them. Names and signatures are stable.

## ⚠️ Correction to the addendum's Proposition 3.3 display

The paper *prints* `a(g) + c_g + 4π(g+1)·log(2π) = 0` (verified on the
rendered page). This is a typo: dimensionally inconsistent, contradicted by
the paper's own Remark 3.4 (`a(g) = −4(g+1)·log(2π) − c_g`), and direct
algebra gives `a(g) + c_g = −4(g+1)·log(2π)`. Proved as `prop33_corrected`
(the π-free form).
-/
