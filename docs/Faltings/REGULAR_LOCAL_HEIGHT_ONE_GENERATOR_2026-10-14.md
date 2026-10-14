# Checked regular-local height-one generators

Focused producer and ordinary audit2 passed on 2026-10-14 under the unchanged Lean 4.28 / Mathlib pin. The frozen source's historical SOURCE ONLY header is superseded by this source-bound acceptance note.

`local_heightOne_principal_of_regular_dim_le_two` proves that a height-one prime P in a Noetherian local ring A is principal when the actual maximal-ideal generator count equals ringKrullDim A and ringKrullDim A ≤ 2. It extracts a finite generating set from pinned SpanRank, handles generator counts one and two, and reuses the checked principal-maximal and quotient/Nakayama lemmas. No external regular-local factoriality package, depth assumption, supplied Cartier frame or ideal generator is assumed.

`local_heightOne_regularGenerator_of_regular_dim_le_two` additionally assumes A is a domain and produces an actual t with P = span{t}, t ≠ 0 and injective multiplication by t. Height one excludes the zero ideal.

Exact producer SHA256 3299cd391c9f686071eef795bdc87a54dd391a4c3fcb69baf5d8ba3faa45e6c5; audit SHA256 8769470e01eb23fbe6d573a6abad3b13f8e24b8621388569ea2ae03043e849f0. Producer exit 0 (4.81s), ordinary audit exit 0 (3.01s), two axiom reports restricted to propext, Classical.choice and Quot.sound. Genuine own-header imports and retained predecessor artifacts were hash-qualified; no whole-branch or CI result is claimed.

The original arithmetic surface must still supply its genuine regularity and local dimension bound, and its SAME component immersion ideal must be identified with the height-one localized prime. The weaker ProjectiveFlatRelativeCurve record has no regularity premise and has not been strengthened. Integrality of the original model supplies domain stalks. The next literal kernel/vanishing-ideal/affine-prime identification remains a separate cut. Spreading local generators into genuine ideal-sheaf frames, constructing O(D+C) with the canonical divisor inclusion, actual component finite-field cohomology/RR, and volume-exact metric/global pairing comparisons remain open. Existing PositiveTwist and foundational RR donors remain the downstream route.
