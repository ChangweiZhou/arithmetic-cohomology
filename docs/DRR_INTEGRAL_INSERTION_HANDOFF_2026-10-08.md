# DRR integral insertion checkpoint — 2026-10-08

Branch: `codex/parshin-ramification`. Implementation base: `52df45f7004f50f3be1dc897e2b0605b3bb0f789`. Publication includes the additive analytic checkpoint `9a692e535a3b29b4f6cf27d36ed71c20724acdd4`; the verification receipt records the exact publication parent and unchanged import-closure hashes.

This round constructs actual integral determinant-module maps for degreewise exact two-term complexes. It advances the insertion-map part of DRR beyond Picard-class identities. It does not prove full geometric DRR, global Mumford normalization, or a Quillen isometry.

## Construction and exact hypotheses

Let `R` be a commutative ring, `K` a field with an `R`-algebra structure, and consider actual short exact rows

\[
0\longrightarrow A^i\xrightarrow{\iota_i}B^i\xrightarrow{q_i}C^i\longrightarrow0,
\qquad i=0,1.
\]

`ExactRow` contains these linear maps, injectivity, surjectivity and exactness. `ExactTwoTerm` contains two such rows and actual differentials with both commuting squares. Neither structure contains a determinant identity, RR formula, or metric conclusion.

An integral section `s_i` of `q_i` gives the actual equivalence

\[
e_i:A^i\oplus C^i\longrightarrow B^i,
\qquad (a,c)\longmapsto\iota_i(a)+s_i(c).
\]

If `C^i` is projective, `ExactRow.chooseSection` constructs a section by projective lifting over `R`. This is the only choice in `canonicalInsertionMap`. It is not a generic-fibre splitting substituted for an integral one.

Each term has supplied `IntegralDeterminantData`: a finite generic basis and an invertible submodule of `K` proved equal to the determinant ideal of the actual canonical image lattice. Over a Dedekind domain with its fraction field, the existing `IntegralDeterminantData.ofBasis` constructs these lattices from genuine generic bases of finite modules. For the determinant-line maps we assume `FaithfulSMul R K`. Finite projective term models are the intended geometric application; the new theorems do not manufacture compatible models for a sheaf exact sequence.

The row scalar `r_i` is the coordinate determinant of `e_i` after scalar extension and ordered basis concatenation. Its nonvanishing and the literal lattice relation are proved:

\[
I_{B^i}=(r_i)I_{A^i}I_{C^i}.
\]

Changing the integral section changes `e_i` by an explicitly constructed upper shear whose determinant is one. The scalar and actual determinant-module map are therefore independent of the section.

Write `LambdaLine I0 I1 = I0 ⊗[R] Dual R I1`. The constructed map is

\[
\lambda(A)\otimes_R\lambda(C)\xrightarrow{\sim}\lambda(B).
\]

In the retained lattice coordinates, on a pure tensor its scalar is

\[
\boxed{(-1)^{\operatorname{rank}A^1\operatorname{rank}C^0}\,r_0r_1^{-1}}.
\]

The degree-one inverse is implemented using the actual dual/inverse-lattice evaluation identification and cancellation of invertible lattices. The crossing sign is an integral unit. The integral map is not selected from an equality of Picard classes.

## Verified statements to consume

All new names below are in `ArithCoh.DRR.InsertionMaps`, except the names explicitly under `ExactTwoTerm`.

| Source | Main names | Content |
| --- | --- | --- |
| `RequestProject/DRR/InsertionMaps/ExactRow.lean` | `rowScalar_lattices`, `rowDeterminantMap`, `rowDeterminantMap_section_independent` | Computed scalar, exact integral lattice relation, actual section-independent row map. |
| `RequestProject/DRR/InsertionMaps/Tensor.lean` | `gradedTensorLambda`, `gradedTensorLambda_coordinate`, `gradedTensorLambda_assoc` | Actual tensor/dual line maps and equality of the two reassociation maps, including the graded signs. |
| `RequestProject/DRR/InsertionMaps/TwoTerm.lean` | `canonicalInsertionMap`, `twoTermInsertionMap_coordinate`, `twoTermInsertionMap_section_independent` | Actual two-term insertion with both sections eliminated. |
| Same source | `ExactTwoTerm.splitDifferential_apply`, `ExactTwoTerm.splitToMiddle_isQuasiIso` | The differential in split coordinates and genuine comparison of the full kernel and cokernel. |
| `RequestProject/DRR/InsertionMaps/Naturality.lean` | `rowScalar_naturality`, `rowDeterminantMap_naturality` | Isomorphisms of actual exact rows transport bases and preserve the same coordinate lattice and actual map, for every target section. |
| `RequestProject/DRR/InsertionMaps/Connecting.lean` | `ExactTwoTerm.connecting_eq_extension`, `ExactTwoTerm.extensionMap_class_section_independent` | The extension block computes the canonical snake connecting map into the full cokernel. |
| `RequestProject/DRR/InsertionMaps/BaseChange.lean` | `extensionInsertion`, `insertionSourceCoordinate`, `extensionInsertion_square` | Scalar extension of the actual integral insertion map and the exact coordinate comparison over a field extension. |

`gradedTensorLambda_assoc` proves tensor reassociation, not independence of all possible compatible finite resolutions, roofs or filtrations. Likewise the row naturality theorem uses bases transported along the actual row isomorphisms; it is not a theorem about arbitrary quasi-isomorphisms of exact triangles.

## The cohomology extension has not been split away

The split differential is proved to be

\[
d_{B,\mathrm{split}}(a,c)=\bigl(d_Aa+\kappa(c),d_Cc\bigr).
\]

The upper-right block `extensionMap` is retained. For every cycle `c` of the quotient complex,

\[
\partial[c]=[\kappa(c)]\in A^1/\operatorname{im}(d_A).
\]

This is equality with Mathlib's actual snake-lemma connecting map. The quotient is the full `TwoTermH1`, with no torsion-free assumption. Section changes leave this cokernel class unchanged. The comparison `splitToMiddle_isQuasiIso` proves bijectivity on kernels and full cokernels, rather than comparing only ranks.

## Shared integral/analytic interface

For `R → K → F` with the stated algebra structures and scalar tower, `extensionInsertion` is the scalar extension of `twoTermInsertionMap`. The source coordinate is scalar extension of the **graded** tensor-line coordinate. On every source vector,

\[
\operatorname{coord}_B\circ\operatorname{extensionInsertion}
=\sigma(r_0r_1^{-1})\,\operatorname{insertionSourceCoordinate}.
\]

The source coordinate already contains `(-1)^(rank A1 * rank C0)`; it must not be counted a second time. The inverse degree-one row determinant is present in `r_0 r_1^{-1}`. These are algebraic coordinate comparisons. They assign no Hermitian metric and remove no analytic torsion or integral index contribution.

The earlier published S6 comparison remains in `RequestProject/DRR/ComplexComparison/`: `integral_transport_to_exterior` and `cohomology_coordinate_transport_norm` compare the actual S6 map after complex base change with finite exterior/finite-cohomology determinant maps, with the target acyclic determinant and source reciprocal explicit. This new insertion checkpoint does not yet prove compatibility of the insertion map with S6 for arbitrary exact triangles.

## Remaining algebraic construction obligations

1. Construct compatible finite perfect models of the genuine divisor-insertion sheaf sequence, and prove independence of their resolution/roof choices with the S6 normalization. The existing actual sheaf insertion and derived six-term exact sequence establish the class formula, but do not supply this coherent line-level realization automatically.
2. Construct normalized finite-flat norm/pairing line maps and their coherence, then identify them with the geometric Deligne pairing. The existing norm tensor theorem is class-level at its conclusion.
3. Construct the global generic Mumford section and prove its universal scalar is an integral unit. The existing tensor-power descent theorem proves the implication once that input is available; a generic nonzero scalar or Picard equality does not supply it.
4. Glue the node cotangent presentations into the global cotangent/determinant comparison, with the same globally normalized Mumford section. The proved `xy=t^e` cokernel length and boundary-degree bookkeeping do not by themselves prove this identification.

Codex accepts the user's revised split: integral coherent insertion/pairing maps, global Mumford normalization and global-to-local node comparison remain on this side. The analytic owner continues line-valued Dolbeault/cohomology, harmonic/spectral and Quillen realization, and Vasiu separately. Relative RR is reused. The shared interface is the actual S6 integral determinant map after complex base change and the finite Hermitian determinant map, retaining torsion, duals and signs. No new metric conclusion is assumed here.

## Verification and publication scope

The adjacent `.verification.json` and `.focused-check.txt` record the final frozen source hashes, compiler execution-chain hashes, focused Lake command, exhaustive module declaration counts and transitive axiom results. The audit includes public, private and generated declarations and requires each to be kernel checked. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

The final focused gate passed **8,052 Lake jobs**. It audited **155 declarations across 6 implementation modules**, including private and generated declarations. All were kernel checked, and the transitive axiom set was exactly `propext`, `Classical.choice`, `Quot.sound`. The source scan passed over 27 local Lean files in the import closure. The compiler chain and frozen source/configuration hashes were unchanged. Fast-forwarding the two additive analytic commits also preserved every frozen import-closure hash.

This checkpoint uses a focused package/import-closure gate. The concurrently edited `Genus3MixedGraph` package is outside its ownership and import closure. No full build of that evolving union is claimed. Its owner will coordinate the shared source freeze and full integration gate when the graph package is ready.
