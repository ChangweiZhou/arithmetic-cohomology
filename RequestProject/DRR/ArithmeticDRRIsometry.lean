module

public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma1
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma2
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma3
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma4
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma5
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma6
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma7
public import RequestProject.DRR.IsometryDegreeBridgeCounterexample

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

**Evidence-bounded status (Claude DRR audit, 2026-10-10).**
* HEAT-ZETA: model-level norm algebra landed (Lemma 6) —
  `quillenMetrizedLine` is an explicitly rescaled one-generator
  `M5MetrizedLine`; `quillen_anomaly_eq` is definitional for freely
  supplied `logT`, not the geometric Quillen/Bott–Chern theorem.
  The formerly impossible `anomaly_ag` field was removed.
  `arithmeticDRR_isometry_quillen` proves only the model cocycle;
* WENTWORTH: scalar algebra only (Lemmas 6–7) — `WentworthConstants` with proved sum
  relation (`ofWentworth`, `totalDefect_wentworth_sum`); the 4·log(2π) shift
  identified with a historical raw-expression difference only
  (`shift_reconciliation`, `shift_reconciliation_genus`). The retracted
  comparison is not a production metric convention or isometry proof;
* DELIGNE-CONSTANT: PARTIAL — `ag_factor` proved from defs; the `a(0)`
  evaluation stays conditional on named `A0SpectralData`. The universal
  comparison is now `DeligneUniversalComparison`, an explicit missing
  *composite* Quillen-to-Arakelov geometric statement, not equality of
  the fibre-dependent Quillen/L² anomaly to `a(g)`;
* MUMFORD-GLUE: LANDED as a theorem family — `global_mumford_canonical`,
  `global_mumford_geometric_hodge`, 2-torsion isolation
  (`comparisonDefect_sq_eq_one`, `mumfordDifference_exact_of_odd`); the
  Pic-level `hmum` bridge to `absoluteRR_up_zero` is NOT derived (system
  formalism vs `CommRing.Pic` formalism — no proved identification; tracked
  as its own ledger entry);
* GAGA-DET: conditional comparison algebra (Lemma 7) —
  the data `GagaComparisonData` supply the H⁰ surjectivity and H¹
  bijectivity; the modeled determinant defect equals a scalar log
  only after a supplied identification and proportionality premise.
  None constructs those comparison maps for the actual curve.
* DEGREE FORM: conditional numerical rearrangement (Lemma 5) —
  `IsometryDegreeBridge I` supplies two degrees and one signed relation
  for the specified map. The universal relation for arbitrary complex
  scalars was inconsistent. Actual integral/finite-place realization and
  agreement with the arithmetic degree-sign convention remain open.
-/

@[expose] public section

namespace ArithCoh.DRR.Isometry

/-- Explicitly quarantine the legacy degree bridge: it is impossible to
instantiate because a fixed degree cannot vary with the scalar of an
isomorphism of two identical metrized lines. This does not rule out the
genuine fixed-scalar number-field theorem in Noether.Comparison. -/
theorem no_legacy_universal_degree_bridge : ¬ Nonempty LegacyUniversalDegreeBridge := by
  rintro ⟨B⟩
  exact no_universal_isometryDegreeBridge B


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
  , ("Constant pinning algebra after explicit DeligneUniversalComparison hypothesis", true)
  , ("Conditional Deligne factorization after composite geometric comparison", true)
  , ("Algebraic exactness after adjusting target by its observed defect (tautology)", true)
  , ("Conditional (N)-shape algebra for the specified DRR input", true)
  , ("Legacy (N) shape via impossible universal IsometryDegreeBridge", false)
  , ("Fixed-scalar arithmetic Noether with both original defects (Noether.Comparison)", true)
  , ("Node-weighted fixed-scalar assembly (source candidate; unchecked)", false)
  , ("δF as norm defect, decision A (m5DeltaF, defined)", true)
  , ("Modeled generator norm and algebraic anomaly = −logT", true)
  , ("Wentworth c_g/a(g)/a(0) defs + sum relation (WentworthConstants)", true)
  , ("a(g)=(1−g)a(0) factorization from defs (ofWentworth.ag_factor)", true)
  , ("Master equation with Quillen metric (arithmeticDRR_isometry_quillen)", true)
  , ("a_g + c_g collapse via sum relation (totalDefect_wentworth_sum)", true)
  , ("Small-time heat expansion details (HEAT-ZETA ongoing)", false)
  , ("Bott–Chern anomaly formula (named analytic input)", false)
  , ("Actual cohomological determinant Quillen metric identification", false)
  , ("Geometric composite Deligne universal constant comparison", false)
  , ("Actual GAGA H0 onto and H1 bijective constructed from the curve", false)
  , ("Global integral Mumford normalization and canonical Pic comparison", false)
  , ("GAGA data-to-defect comparison with supplied maps and scalar", true)
  , ("Conditional Mumford gluing/2-torsion statements with supplied dictionary/data", true)
  , ("Mumford normalization hmum at Pic level (bridge: system-level gluing \
      → absoluteRR_up_zero hypothesis; formalisms unidentified)", false)
  , ("Faltings-correction = c_g + shift identification (WENTWORTH; \
      Faltings-δ formula proved, metric-defect bridge analytic)", false)
  , ("a(0) analytic evaluation (DELIGNE-CONSTANT; conditional on named \
      A0SpectralData; torsion = a(g) needs Bott–Chern)", false)
  , ("Historical raw-expression difference only, (1−g)-propagated \
      (shift_reconciliation, shift_reconciliation_genus)", true)
  , ("Actual arithmetic realization of scoped IsometryDegreeBridge I", false)
  ]


/-- The old universal generator-scalar degree bridge is contradictory, as
proved by `IsometryDegreeBridgeCounterexample.no_universal_isometryDegreeBridge`.
Its conditional consequence must NOT be counted as a proved Noether theorem.
The actual replacement is the fixed original scalar and integral lattice of
`Noether.Comparison`; node specialization is recorded as uncompiled source. -/
theorem drrIsometryLedger_noUniversalDegreeBridge :
    ("Legacy (N) shape via impossible universal IsometryDegreeBridge", false) ∈
      drrIsometryLedger := by decide

/-- A source-level regression: the geometric Quillen metric is NOT
constructed by the one-generator norm model. This verifies the ledger
classification rather than assuming the missing geometric theorem. -/
theorem drrIsometryLedger_noGeometricQuillen :
    ("Actual cohomological determinant Quillen metric identification", false) ∈
      drrIsometryLedger := by decide

/-- A source-level regression: a conditional comparison using supplied
`GagaComparisonData` is not an actual H⁰/H¹ GAGA equivalence. -/
theorem drrIsometryLedger_noGeometricGaga :
    ("Actual GAGA H0 onto and H1 bijective constructed from the curve", false) ∈
      drrIsometryLedger := by decide

/-- A source-level regression: exact global MUM normalization in the
project's actual integral Picard formalism is a separate goal. -/
theorem drrIsometryLedger_noGlobalMumford :
    ("Global integral Mumford normalization and canonical Pic comparison", false) ∈
      drrIsometryLedger := by decide

end ArithCoh.DRR.Isometry
