# The actual finite-place fibre on native stalks

The vertical Riemann–Roch obligation uses the original geometric fibre, including its nonreduced structure. This checked module now localizes the previously checked original section-kernel comparison to the literal scheme stalks.

For the actual finite-flat Cartier divisor `E` over `Spec (𝓞 K)`, a height-one base prime `v`, and a point `z` on its genuine fibre `E_v`, the three declarations in `ArithCoh.Faltings.Calculus` are:

- `originalVerticalFibreStalk_kernel`: the kernel of the original `E_v → E` stalk map is the extension of the actual base residue-point kernel through the original structure map and germ map.
- `originalVerticalFibreStalkQuotientEquiv`: the quotient of the original `E` stalk by that ideal is isomorphic to the actual `E_v` stalk.
- `originalVerticalFibreStalkQuotientEquiv_mk`: every stalk element is sent by the original fibre-immersion stalk map, with no independent normalization.

The proof derives the fibre immersion's closedness and uses the previously checked affine section kernel plus `closedImmersion_stalkMap_kernel_of_isAffine`. It assumes neither the sought kernel equality nor a replacement fibre model. The producer and ordinary five-declaration axiom audit passed; reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The six unchanged geometric predecessors were rechecked in bounded individual calls after the runtime reset. No broad compatibility facade is imported or claimed checked.

## Exact remaining RR edge

The incoming source-only `OriginalVerticalFibreAtPrimeKernel` left native-stalk transport open. At fresh source pin `43539c75`, `OriginalHorizontalVerticalStalkKernelBridge` already reuses the checked generic stalk theorem to write that kernel identity and its restricted surface-ideal germ version. The present checked module also constructs the actual fibre-stalk quotient and preserves its projection, over the smaller original structure-map/divisor interface. The incoming bridge is preserved and is not included in this check.

`OriginalVerticalIdealFromBase` already supplies a source-only ideal-sheaf base-change identity. The next necessary join is to identify the actual surface-stalk ideal image under `E.ι` with the ideal in the new quotient, reusing these incoming statements, then derive the residue-weighted local lengths and the cohomological arithmetic Euler-characteristic increment `hVertical` in `rr_of_three_local_insertion_rules_global`.

Those length and Euler-characteristic statements are not conclusions of this module. The horizontal same-`arithmeticInsertion` Green norm, canonical-area comparison, infinite increment and divisor decomposition remain independent endpoint obligations.

