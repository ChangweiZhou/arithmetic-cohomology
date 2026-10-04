# S6: the actual affine S3B Hom row computes modern Ext

The all-column S3B section complex is now an actual projective resolution over each affine coordinate ring on an affine open contained in a standard projective chart. Its omegaPN-valued Hom cochain complex computes the project's modern categorical Ext. The complementary-twist coordinates of its actual differential are exactly the transposed matrix entries already retained in G_F.

## Checked consumers

- `s3bAffineSectionResolution` retains every original `resolutionTerm`, the actual section differential of `s3bTwistDifferential`, and the actual zero-degree presentation `resolutionπ`. Its explicit differential and augmentation formulas are proved. Exactness uses the existing affine section arguments; term projectivity is proved from genuine finite-twist coordinates.
- `homologyLinearYonedaEquivExt` identifies homology of that prescribed Hom complex with `CategoryTheory.Abelian.Ext` in every degree, including zero. It uses the existing actual cycle/boundary quotient and modern projective-resolution Ext API. Its value on a closed cochain is the original `extMk` class. Precomposition and postcomposition retain the actual representing maps.
- `twistSumSectionHomEquiv` is the actual finite sum of canonical twist products, certified by its evaluation and restriction formulas. Coordinates prove bijectivity of that literal map.
- `twistSumSectionTranspose` is independently defined using the original sheaf entries, coproduct injections and canonical multiplication. Its full Hom comparison is precomposition by the original section map. Its Laurent expansion uses the unchanged `twistSumMat` entries, with source and target slots exchanged.
- `s3bAffineHomRowTermEquiv_d` specializes that equality to every actual S3B differential.
- `s3bAffineHomRowExtEquiv` and its class formula compute the modern Ext of the actual resolved sections with values in actual omegaPN sections.
- `s3bAffineDualDifferential_laurent`, together with the degree/rank/matrix identities, identifies every resulting row with the original `PolyData.dual` data used by `s3bDualTotalCech`.

The ring is `Γ(PN,V)`. Assumptions are the existing noetherian base ring, finitely presented sheaf F, affineness of V, and containment of V in a standard chart. Only the resolution terms are proved projective. No flatness or projectivity assumption on F is added, and no resolution term is removed.

The row index is the nonnegative resolution degree. G_F's existing totalization remains `dCech + (-1)^(N-k) d_hor`; the trace remains directed from G_F to D_N(P).

## Verification and boundary

Six production modules and one focused audit have matching passing source/import/artifact receipts. Seventeen complete named types and closures use only `propext`, `Classical.choice`, and `Quot.sound`. Compiler limits are unchanged.

- [Evidence manifest](../verification/s6-affine-s3b-ext-20261004/manifest.json)
- [Complete focused types and axiom closures](../verification/s6-affine-s3b-ext-20261004/type-axiom-audit.log)

The previous publication completed chosen-atlas descent of the actual quotient-ring top Ext sheaves to the existing normal determinant. This update supplies the actual affine Hom-row input. The next geometric consumer must transport the L and omegaPN coefficient frames, prove their actual restriction compatibility, and assemble the total comparison. For codimension c with c+1=N, that comparison must identify H^(c+q)(G_F) with H^q(omegaAdj tensor L-inverse), preserving degrees N-1 and N and the existing negative transpose. These geometric identifications are not inferred from the affine Ext isomorphism alone.

Derived Serre assembly and canonical integral determinant transport, including model independence and trace compatibility, remain open. No full S6, embedding independence, canonical SERRE_lambda, or full project build is claimed.
