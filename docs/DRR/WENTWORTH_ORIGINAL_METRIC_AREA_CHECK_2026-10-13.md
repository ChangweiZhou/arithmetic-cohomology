# Original metric and area prerequisite check — 2026-10-13

The unchanged `ComplexFibreSmoothLineMetric` and `ComplexFibreSmoothAreaDensity` sources now pass with an ordinary eight-endpoint recursive axiom audit. Each report uses only `propext`, `Classical.choice`, and `Quot.sound`.

For a number field, its actual projective flat relative curve, a complex embedding, a smooth relative-dimension-one generic fibre, and a locally rank-one sheaf, the constructors produce a positive smooth coefficient Hermitian metric and positive smooth area density on the actual frame-chart atlas. The explicit partition constructions satisfy the genuine transition and squared-Jacobian laws. The audit also checks the original line-area and dbar-density compatibility identities.

The two producers took 5.477 and 4.433 seconds; the ordinary audit took 34.207 seconds under the unchanged 180-second/6500-MiB limits. Their 109 retained prerequisite families were recursively source/config/setup/artifact qualified; no prerequisite compiler invocation ran. The complete project closure contains 112 modules including the audit.

This atomic integration reuses eleven already checked Faltings counterpart repairs: explicit official imports, the narrowed TwoChartGluing imports, and one explicit Mayer–Vietoris rewrite application. Public theorem statements are unchanged; downstream modules relying on incidental broad imports have not been rebuilt.

The two producer source bytes already existed on Wentworth at `a62a6701887e39049b46fa05da850493e805709d`. This check does not identify the constructed metric with Arakelov/Quillen data. Global area integration, real exterior density/range, original geometric continuation attachment, and Fredholm/determinant comparison remain separate validation or mathematical gates. Earlier broad compatibility facades remain uncompiled; no full-branch build is claimed.
