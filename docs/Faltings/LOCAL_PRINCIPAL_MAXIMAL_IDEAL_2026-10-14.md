# First regular-to-Cartier local prerequisite: principal maximal ideal

Focused checked on 2026-10-14, Lean 4.28.0 and unchanged pinned Mathlib.

`local_principalIdealRing_of_maximalIdeal_principal` proves that a commutative Noetherian local ring whose maximal ideal is principal is a principal ideal ring. No domain or reducedness hypothesis is used, so this includes zero maximal ideal and Artinian/nonreduced quotient rings.

The proof reuses pinned Krull intersection, takes the first power of the maximal ideal not containing a nonzero ideal, and obtains a unit-times-power generator. The zero ideal is handled directly. No external port, toolchain change, regular-local package or MCM/depth theorem is used.

Producer SHA256 63348d63c1770cb1c3143458ca37c3cfed08e1fee582fb111a0b1428b85dffb9; audit SHA256 e07d1187cc6a33de1281471c44dd73f8865c304a4cfc2b94d60b152228f33b6f. Producer exit 0 (4.10s), ordinary importing audit exit 0 (2.98s), one axiom report using only propext, Classical.choice, Quot.sound. Actual own-header imports were hash-qualified; no broad build or CI result is claimed.

This is the first local algebra prerequisite of the existing original-component Cartier gap. Next, for the same prime stalk ideal P and a genuine maximal-ideal generator x outside P, identify P/xP with its literal image ideal in A/(x), then lift a generator using the existing Noetherian finite-generation/Nakayama theorem. The two-generator maximal-ideal case is still source-only. The original regularity hypotheses, dimension-at-most-two attachment, actual prime-stalk/height identification, nonzerodivisor generation and ideal-sheaf local frames are still open. No hCartier or hPrincipal assumption is substituted for those geometric proofs, and no RR gap is closed here.
