# DRR Mumford section to genuine Noether degree ledger — 2026-10-11

**Status:** source candidate; no local Lean toolchain, no CI or axiom receipt. CP1, CP2, and the true geometric metric normalization remain OPEN.

## What the repository already proved

Parshin/MetrizedLine.lean proves number-field arithmetic degree, rational-section independence and the number-field product formula, with correct real/complex place weights. DRR/Noether/Comparison.lean and PoweredComparison.lean prove the actual finite/infinite comparison ledger and its degree consequence. Mumford/GenericLine.lean, RootDescent.lean and CriticalPathLocalGlobal.lean prove local-to-global descent for a chosen rational Mumford section, conditional on its actual orders. DRR/Noether/Boundary.lean proves actual nodal correction lengths and arithmetic degrees, but not their gluing into the original surface's global discriminant.

The unverified, redundant generic finite-sum candidate MumfordDegreeComparison.lean and its audit are retired by this commit.

## The missing exact bridge (derived here)

Let I=lambda(O)^12 and J=<omega,omega> be the fractional ideals in chosen original geometric generic frames. The discriminant O(Delta) is D=divisorIdeal K (-delta), so count_v D=-delta_v. Let c be the fixed nonzero original Mumford section in the uncorrected generic difference line I*J^(-1).

The original Mumford.sectionOrd gives

    ord_v(c; I*J^(-1)) = -count_v((I*J^(-1))*(c^(-1))).

If the same actual section has the CP2 geometric local orders delta_v, the Dedekind factorization theorem implies

    (I*J^(-1))*(c^(-1)) = D
    (c^(-1))*I = J*D.

The scalar required by the existing Noether map I -> J*D is thus c^(-1), NOT c. MumfordSectionBridge.lean proves the fractional ideal identification directly from the existing sectionOrd, and reuses Noether.noether_degree_of_integral_comparison to derive

    12 deg(lambda) = deg(kappa)+deg(O(Delta))
      + sum_{w|infinity} m_w * infiniteDefect(lambda^12, kappa*O(Delta), c^(-1), w).

This retains the analytic norm discrepancy. The separate theorem noether_degree_of_mumford_section_isometry gives the zero-defect degree equality only if the SAME canonical comparison satisfies

    log|c^(-1)|_w + logMetric_kappa(w) + logMetric_Delta(w)
      = 12 logMetric_lambda(w).

Neither this metric equation nor the actual Quillen/Faltings/Deligne constants a(g), c_g, and 4 log(2pi) are claimed to be proved.

## Legacy false degree hypothesis

ArithmeticDRRIsometry_Lemma5.IsometryDegreeBridge requires a scalar-independent degree function to satisfy deg(L1)=deg(L2)+m5NormDefect(L1,L2,mu) for EVERY nonzero complex mu. With L1=L2 a unit-norm line and mu=2, it forces 0=-log 2. It is uninhabited, making downstream results conditional on it vacuous. IsometryDegreeBridgeCounterexample.lean states this contradiction. Do not use that bridge for genuine arithmetic Noether; the valid proof is the existing number-field product-formula path.

## Next direct proof obligations

1. CP1: construct canonical generic Mumford section c from actual determinant, norm-defined Deligne pairing, and comparison coherence, not an arbitrary line equivalence.
2. CP2: compute ord_v(c)=delta_v from nodal/lci geometry and prove the actual cotangent boundary lattice equals divisorIdeal K (-delta).
3. CP3: instantiate the new ideal equality in the original determinant-line/isomorphism framework and extend to all line bundles with base-change and Koszul coherence.
4. CP4: establish the true GAGA determinant-line and Quillen/Faltings/Deligne isometry with correctly pinned constants.

Local tests: 20,000 random rational-number-field fractional-ideal/infinite-norm identities and 20,000 scalar direction/defect-sign regressions passed. The two new axiom audit files are only source requests: they have not been executed by Lean.
