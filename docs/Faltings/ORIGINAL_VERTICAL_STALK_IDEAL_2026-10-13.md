# Original vertical ideal sheaf at the horizontal stalk

The incoming vertical RR proof now has a checked restricted-ideal attachment. `OriginalVerticalFibreStalkIdeal` works with the literal structure map `p` and its original finite-flat Cartier divisor `E`; setting `p = C.f` gives the paper's original curve data.

- `originalVerticalFibreIdeal_comap` derives that the genuine meeting-fibre immersion's kernel ideal sheaf is the pullback along `E.ι` of the original vertical fibre immersion's kernel.
- `originalVerticalFibreStalk_kernel_verticalIdeal` identifies the actual meeting-fibre stalk-map kernel with the germ image of this restricted vertical ideal on `E`.

Both use the original fibre squares, the official closed-immersion ideal pullback theorem, and the checked native-stalk comparison. No desired ideal equality or local length is a premise. This adapts the incoming `OriginalVerticalIdealFromBase` and `OriginalHorizontalVerticalStalkKernelBridge` proof to their smaller structure-map/divisor interface. The original named vertical ideal is definitionally `(C.f.fiberι vp).ker`, as in `ForwardVerticalFibreIdealSupport`.

The module and ordinary audit2 passed. Both axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. Eight unchanged checked project predecessors were retained; the ten-source selected closure introduces no compatibility facade change. The broad incoming files are preserved and were not compiled by this check.

## Next exact RR obligation

Fresh incoming source `OriginalHorizontalVerticalStalkComapCriterion` at `e098d238` isolates the remaining equality: the germ image of the restricted vertical ideal must equal the image of the original **surface** vertical stalk kernel under `E.ι.stalkMap`. Its equivalence and conditional finite-length consumer are source-written and uncompiled. The equality itself is still to be proved.

The present theorem is in the horizontal divisor stalk; it does not yet identify the ambient surface intersection quotient. After that exact map comparison, the residue-weighted lengths and actual arithmetic Euler-characteristic increment `hVertical` remain to be attached. No horizontal Green norm, canonical-area, infinite-increment or divisor-decomposition closure is asserted.

