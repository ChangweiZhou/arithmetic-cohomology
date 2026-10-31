# Original finite extension model: checked narrow route

Date: 17 October 2026.

## Result

Four recovered Core source owners compiled successfully with Lean 4.28.0 and Mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The independent audit compiled and its 13 named endpoints report only `propext`, `Classical.choice`, and `Quot.sound`.

The exact sources, producer-receipt digests, dependency hashes and verification scope are bound in [the checked receipt](../verification/original-extension-core-20261017/checked-receipt.json). The [audit source](../Verification/OriginalExtensionCoreAudit.lean) and [exact compiler axiom output](../verification/original-extension-core-20261017/axiom-audit.log) are included. This is a focused narrow-import verification, not a full-branch build or a remote CI pass.

## Mathematical scope

For a supplied degreewise exact two-term row `E`, a genuine finite projective model `M` of its kernel differential, and projective quotient cycles, the construction retains the actual off-diagonal extension block and gives a genuine chain map to the original middle complex. It proves strict compatibility with the original injection and quotient maps, and identifies the finite extension class with the original snake connecting homomorphism in the full integral cokernel.

The augmentation is a quasi-isomorphism when the quotient H¹ is zero. Finiteness of quotient H⁰ additionally supplies the finite projective middle model. No vanishing of kernel or middle H¹, and no removal of integral torsion, is imposed.

## Chosen import chain

Consumers of this checked route should import `RequestProject.DRR.InsertionMaps.ExtensionSequenceCore`. Its narrow chain includes:

- `ExtensionModelCore`: actual extension block, corrected lift, differential and augmentation.
- `ExtensionModelQuasiIsoCore`: the H⁰/H¹ proofs and finite projective middle model.
- `ExactTwoTermConnectingCore`: the original snake connecting map.
- `ExtensionSequenceCore`: finite exact sequence, actual maps, strict augmentation squares and connecting-class compatibility.

Four necessary donor files were absent from the publication base and are added with their exact previously checked bytes: `Arith/ProjectiveRangeLiftingCore`, `DRR/AcyclicCokernelSurjectivityCore`, `DRR/InsertionMaps/AmbientExactTwoTermMapsCore` and `DRR/InsertionMaps/ExactTwoTermCore`. Their project imports close through the seven qualified donor files plus the four new owners. The other three donors already match the accepted source hashes and remain unchanged. All other imports are official Mathlib. Donor artifacts were qualified and reused by the focused check; the donors were not recompiled in that gate.

Broad recovered owners, including `ExtensionModel`, `ExtensionModelQuasiIso`, `ExtensionSequence` and `Connecting`, remain untouched. They may define the same declarations as these narrow owners. Coexistence of broad and narrow imports has not been checked; do not mix the two owner chains or infer aggregate-import compatibility from this receipt.

## Source-label provenance

The four newly checked Core files retain their earlier “Source-only recovery candidate; uncompiled” preparation comments byte-for-byte. Those comments record the recovery stage. The exact source hashes in this receipt supersede that preparation status: these particular bytes subsequently compiled in the focused check completed at 16:39 UTC on 17 October 2026. The files were not silently rewritten after verification.

## Remaining gaps

This closes the recovered finite-extension machinery substep for the stated algebraic input. It does not instantiate that input for the full geometric arithmetic-surface receiver. The geometric row/model/quotient hypotheses, ambient two-stage and determinant coherence, model/choice/base-change compatibility required by the final route, the canonical Mumford comparison and its local orders, and the Faltings/Quillen metric identification remain separate obligations. No full DRR or Riemann–Roch completion is claimed.
