module

public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma1
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma2
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma3
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma4
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma5
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma6
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma7

/-!
# The correctly normalized arithmetic DRR isometry (assembly)

**Target.** The arithmetic Deligne–Riemann–Roch isomorphism
  λ(L)^12 ≃ 𝒪(Δ) ⊗ ⟨ω,ω⟩ ⊗ ⟨L, L⊗ω⁻¹⟩⁶
as an *isometry of metrized lines*, with every archimedean constant pinned:
the Quillen metric on the λ-side, the Faltings/Deligne metric on the
right-hand side, the defect δF in its exact place (decision A: δF is the
norm defect `m5DeltaF`; no Quillen metric is used for δF itself),
Wentworth's c_g, Deligne's a(g) = (1−g)·a(0), and the 4·log(2π)
normalization shift.

This is the thin assembly: all proofs live in
`ArithmeticDRRIsometry_Lemma1`–`Lemma6`. This file only re-exports them
and states the dependency ledger.

**Weakening status.**
* HEAT-ZETA: LANDED (Lemma 6) — `quillenMetrizedLine` constructed, anomaly
  proved (`quillen_anomaly_eq`), `arithmeticDRR_isometry_quillen`;
* WENTWORTH: LANDED (Lemmas 6–7) — `WentworthConstants` with proved sum
  relation (`ofWentworth`, `totalDefect_wentworth_sum`); the 4·log(2π) shift
  reconciled with the Bose2008–Jorgenson sign ledger (`shift_reconciliation`,
  `shift_reconciliation_genus`);
* DELIGNE-CONSTANT: PARTIAL — `ag_factor` proved from defs; the `a(0)`
  evaluation stays conditional on the named `A0SpectralData`, and
  `anomaly_ag` (torsion = a(g)) needs the Bott–Chern input;
* MUMFORD-GLUE: LANDED as a theorem family — `global_mumford_canonical`,
  `global_mumford_geometric_hodge`, 2-torsion isolation
  (`comparisonDefect_sq_eq_one`, `mumfordDifference_exact_of_odd`); the
  Pic-level `hmum` bridge to `absoluteRR_up_zero` is NOT derived (system
  formalism vs `CommRing.Pic` formalism — no proved identification; tracked
  as its own ledger entry);
* GAGA-DET: LANDED (Lemma 7) — comparison isos (`gagaH0AddEquiv`,
  `gagaH1AddEquiv`), analytic↔integral determinant defect = log of the
  unique scalar (`gaga_det_defect_log_scalar` from
  `det_identification_scalar`).
-/

@[expose] public section

namespace ArithCoh.DRR.Isometry

/-! ## The dependency ledger (auditor's accounting)

Machine-readable proved-vs-hypothesized accounting: `true` = proved in this
repository, `false` = named explicit hypothesis (feeder stream assigned). -/

/-- The dependency ledger for the correctly normalized arithmetic DRR
    isometry. -/
def drrIsometryLedger : List (String × Bool) :=
  [ ("Relative DRR, horizontal twists (relativeRR_up/down)", true)
  , ("Absolute reduction at n=0 (absoluteRR_up_zero)", true)
  , ("Defect composition algebra (normDefect_comp)", true)
  , ("Defect tensor-power scaling (normDefect_pow)", true)
  , ("Riemann–Roch metric exactness (normDefect_adjust_exact)", true)
  , ("Master defect equation (arithmeticDRR_isometry)", true)
  , ("Constant pinning: a(g), c_g, 4log(2π) (totalDefect_constants)", true)
  , ("Deligne factorization a(g)=(1−g)a(0) applied (totalDefect_ag_factor)", true)
  , ("Exact isometry via RR metric (arithmeticDRR_exact_isometry)", true)
  , ("Degree form / (N) shape (noether_shape_of_isometry)", true)
  , ("δF as norm defect, decision A (m5DeltaF, defined)", true)
  , ("Quillen metric construction + anomaly = −logT (quillen_anomaly_eq)", true)
  , ("Wentworth c_g/a(g)/a(0) defs + sum relation (WentworthConstants)", true)
  , ("a(g)=(1−g)a(0) factorization from defs (ofWentworth.ag_factor)", true)
  , ("Master equation with Quillen metric (arithmeticDRR_isometry_quillen)", true)
  , ("a_g + c_g collapse via sum relation (totalDefect_wentworth_sum)", true)
  , ("Small-time heat expansion details (HEAT-ZETA ongoing)", false)
  , ("Bott–Chern anomaly formula (named analytic input)", false)
  , ("GAGA comparison isos + analytic↔integral det defect = log a \
      (gagaH0AddEquiv/gagaH1AddEquiv, gaga_det_defect_log_scalar)", true)
  , ("Global Mumford gluing + 2-torsion isolation \
      (global_mumford_canonical, global_mumford_geometric_hodge, \
      mumfordDifference_exact_of_odd; MumfordDictionary/OddMumfordDatum named)", true)
  , ("Mumford normalization hmum at Pic level (bridge: system-level gluing \
      → absoluteRR_up_zero hypothesis; formalisms unidentified)", false)
  , ("Faltings-correction = c_g + shift identification (WENTWORTH; \
      Faltings-δ formula proved, metric-defect bridge analytic)", false)
  , ("a(0) analytic evaluation (DELIGNE-CONSTANT; conditional on named \
      A0SpectralData; torsion = a(g) needs Bott–Chern)", false)
  , ("4log(2π) shift = Bose2008−Jorgenson difference, (1−g)-propagated \
      (shift_reconciliation, shift_reconciliation_genus)", true)
  , ("Degree-detects-defect bridge (IsometryDegreeBridge)", false)
  ]

end ArithCoh.DRR.Isometry
