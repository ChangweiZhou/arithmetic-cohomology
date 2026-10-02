# Handoff toward S6: S5A contribution

S5A is not accepted yet. This is a progress handoff, not a proof-completion certificate.

## Checked ambient interfaces

All declarations below are in `ArithCoh.PNSerre`, except the canonical twist abbreviation.

- `ArithCoh.Projective.omegaPN R N`: the sole canonical `PNTwist R N (-(N+1))` definition, shared with S5B.
- `pnTrace`, `pnTrace_laurentC`, `pnTrace_unique`: for N>0, the actual base-linear top trace extracts the all-minus-one Laurent coefficient; the normalized generator maps to one, and normalization uniquely determines the map.
- `pnTraceZero`, `p0CoordinateDuality_eq_cup`: the actual N=0 trace and perfect pairing in every integer twist.
- `serreDualityPN_nonnegative`, `serreDualityPN_induced`: actual H0-by-HN multiplication followed by trace induces a perfect equivalence, proved by the explicit identity pairing matrix.
- `serreDualityPN_reverse`, `serreDualityPN_reverse_induced`: canonical double-dual reversal gives SD2 and preserves the actual pairing.
- `serreDualityPN R N q hq n`: all dimensions and integer twists, with the honest degree condition `hq : q ≤ N`. Natural subtraction is not used outside its valid range.
- `serreCoefficientComparison`, `serreCoefficientComparison_natural`: the actual cohomology equivalence for finite-projective coefficient sheaves and its contravariant naturality in coefficient maps.
- `serreCoefficientDuality_nonnegative`, `serreCoefficientDuality_actual`: positive-twist coefficient perfectness agrees with evaluation through the real coefficient-sheaf morphism followed by actual cup/trace, on the spanning tensor-with classes. No basis of a nonfree coefficient module is assumed.

The accepted S4 proof base is commit `97ee96adfef2ba5f5631688156936de84533f0aa`. S5A's checked partial checkpoints are separate from that frozen proof tree; subsequent focused receipts are available in the working branch. The pinned Mathlib commit remains `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

## Not yet an integration input

The concrete comparison with the old P1 Mayer–Vietoris residue normalization is still being proved. Its source differential conventions appear opposite; no accepted trace or P1 definition has been changed. Do not silently choose an orientation in S6 before this comparison is settled.

Finite categorical sums, signed dual complexes, and the actual bounded Cech-total-complex trace/evaluation quasi-isomorphism are still under implementation. A signed differential formula or a termwise perfect pairing is not a completed derived Serre-duality theorem. See `docs/SD3_DERIVED_PLAN.md` for the precise remaining construction.

Ordinary Hom-valued perfectness of arbitrary finite-complex cohomology is false over general bases because of torsion/Ext. The principal complex-level endpoint must be derived; projective-cohomology consequences require explicit hypotheses removing that obstruction.

No endpoint here identifies a dualizing sheaf or proves relative Grothendieck duality for an arbitrary arithmetic surface. S6 must construct the geometric trace/evaluation quasi-isomorphism on the arithmetic surface and compare its actual finite-projective models. Final S5A build, source scan, endpoint axiom audit, and exact acceptance hashes are still pending.
