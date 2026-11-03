# Scoped DRR degree interface synchronization

The DRR branch now reuses the scoped degree interface from main ebf5dd54.
`IsometryDegreeBridge I` concerns one specified DRR input; it does not assert a degree relation for every complex scalar. Its declarations and proof bodies are unchanged.

Checked in the bounded round: the new `ArithmeticDRRScopedDegreeCore`, the ordinary scoped consumer audit, the isolated historical universal-bridge counterexample, and its ordinary audit. All four checks passed; all three recursive axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The two prerequisite cores were reused from exact source-matched retained artifacts. Limits stayed at 180 seconds and 6500 MiB per source.

The discarded universal premise is confined to `LegacyUniversalDegreeBridge`, and the assembly quarantine refers to that historical type. The original Lemma5 public imports are preserved by a compatibility facade. The broad facade and assembly were not built in this narrow round; the changed quarantine consumer shape was checked in the ordinary audit. This is not whole-branch acceptance.

This synchronizes a conditional numerical interface. It does not construct the integral DRR map, its finite-place degrees, the geometric Quillen metric, or a Noether isometry. Newer supported-H0 and S6 determinant/exchange sources on the incoming branch remain separate uncompiled candidates and were preserved.

Detailed compiler, source-binding, and artifact-reuse evidence remains local.
