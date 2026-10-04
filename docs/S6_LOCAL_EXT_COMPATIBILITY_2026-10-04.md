# Local Ext comparison and compatibility

The local Ext round is checked: actual equation-change naturality, localization of the actual Yoneda class, the quotient-linear Ext-to-dual-conormal comparison, independence of the regular equation presentation, and the full flat-restriction square. Four focused audits check 39 named closures, all using only standard axioms. Geometric affine-chart gluing, identification with the global dual resolution, and canonical integral SERRE-lambda remain open; this checkpoint does not complete S6.

## Actual overlap equality

[ExtConormalOverlap.lean](../RequestProject/SerreLambda/ExtConormalOverlap.lean) compares the actual maps on one common quotient. For regular equation families `f` and `g` with `familyIdeal f = I` and `familyIdeal g = I`, the checked endpoint is

```lean
equationExtConormalAtIdeal f hf I hfI =
  equationExtConormalAtIdeal g hg I hgI
```

This is an equality of quotient-linear equivalences from the actual group `Ext (ModuleCat.of B (B/I)) (ModuleCat.of B B) n` to the actual dual exterior power of `I/I²`. The theorem derives an equation coefficient matrix from equality of the ideals. Neither a chosen transition equality nor an invertible ambient-ring matrix is a hypothesis.

The proof combines the actual Yoneda determinant law with [the actual conormal basis computation](../RequestProject/SerreLambda/ExtEquationChangeConormalTransition.lean): the basis matrix is the transpose of the equation coefficient matrix reduced modulo `I`. The resulting dual-generator identity retains the common factor `(-1)^(n*(n-1)/2)` derived from the original resolution's exterior adapter.

## Actual restriction square

[EquationExtRestriction.lean](../RequestProject/SerreLambda/EquationExtRestriction.lean) packages the transported `Ext.mapExactFunctor` map as a genuine semilinear map. Its scalar compatibility is proved from the literal scalar endomorphism square under tensor extension. Its definition precedes any choice of generator.

[ExtEquationChangeConormalRestriction.lean](../RequestProject/SerreLambda/ExtEquationChangeConormalRestriction.lean) constructs the conormal map from the actual `Ideal.mapCotangent`. It sends actual equation classes to the corresponding image classes. Its dual coefficient map is certified by an evaluation identity on every wedge of an arbitrary tuple, as well as on the normalized generator.

[ExtConormalRestriction.lean](../RequestProject/SerreLambda/ExtConormalRestriction.lean) proves the full square for every actual Ext class `e`:

```lean
equationExtConormalEquiv (ρ ∘ f) (equationFamily_regular_of_flat ρ hρ f hf)
    (equationExtRestriction ρ hρ f e) =
  equationConormalDualCoeffMap ρ f hf (equationFamily_regular_of_flat ρ hρ f hf)
    (equationExtConormalEquiv f hf e)
```

The hypotheses are commutative rings, a flat ring map `ρ`, and regularity of the original finite equation family. Regularity after coefficient change is proved. The result includes codimension zero. No field or noetherian hypothesis is used in this algebraic round.

## Verification and earlier parts of this round

Every implementation and audit source included in this checkpoint has a matching focused passing receipt with unchanged source and recursive inputs. The [public verification manifest](../verification/s6-local-ext-20261004/MANIFEST.json) records the exact file hashes and sanitized receipts. No full repository build is claimed.

- `ExtEquationChangeAudit`: ten closures for the actual adapter, differential, orientation, matrix and Yoneda laws.
- `ExtEquationLocalizationAudit`: seven closures for the actual term, row and terminal-functional scalar-extension comparisons.
- `ExtFundamentalClassLocalizationAudit`: nine closures for the actual Ext localization and oriented quotient-linear conormal comparison.
- `ExtConormalCompatibilityAudit`: thirteen closures for the actual overlap and restriction consumers, including the `Ideal.mapCotangent` identification and every-wedge law. It passed at 2026-10-04 04:25:12 UTC.

All 39 closures contain only a subset of `propext`, `Classical.choice`, and `Quot.sound`. The earlier construction reports are [equation changes](ExtEquationChangeReport.md), [resolution localization](S6_EXT_LOCALIZATION_2026-10-04.md), and [fundamental class and conormal comparison](S6_EXT_FUNDAMENTAL_CLASS_2026-10-04.md). Their dated remaining-work descriptions describe those earlier checkpoints; the two squares above are now proved.

## Next actual consumer

The algebraic comparisons must be transported through the existing actual affine-chart identifications for the closed embedding and conormal sheaf, then glued to the existing S5B normal determinant line. This step must use the actual chart restriction maps and actual equation ideals. The preceding same-ideal and flat-ring-map theorems are the algebraic inputs; they do not by themselves construct the global sheaf comparison.

The subsequent chosen-embedding geometric Serre assembly must connect that comparison to the already checked global dual resolution and trace. Integral codifferent compatibility and canonical determinant-line/model coherence remain required. The established S3B, Čech, torsion, finite-projective-model, and shifted-dual gates remain preserved inputs.
