# Actual smooth line sheaves and their natural Dolbeault differential

The three new implementation modules and plain-import audits passed Lean 4.28.0. All 53 named closures are exactly `propext`, `Classical.choice` and `Quot.sound`. The adjacent record identifies source hashes, successful commands and timings. No full repository build was run.

## Sections on arbitrary actual analytic opens

`ComplexFibreOpenLineDescent` restricts each previously constructed algebraic frame chart to an actual analytic open Ω of the complex fibre. The section values are defined only on the resulting genuine chart targets. The underlying coordinate functions, their real Fréchet derivatives and the actual evaluated frame coefficient g_ij are retained.

The degree-zero carrier consists of smooth scalar coefficients satisfying the actual frame relation. The degree-one carrier consists of smooth anti-complex continuous real-linear one-forms satisfying the actual g-weighted pullback relation. Ambient functions outside targets remain auxiliary smoothness witnesses, not extra section values.

Literal coefficient restriction gives complex-linear maps for every inclusion of analytic opens. Their identity and composition laws are proved, producing `complexFibreSmoothLineZeroPresheaf` and `complexFibreSmoothLineOnePresheaf` with values in `ModuleCat ℂ`. The actual restricted charts cover each analytic open when L is locally rank one. Linear top comparisons identify their top sections with the previously checked global degree-zero and degree-one spaces.

## Natural differential with the original global component

`ComplexFibreOpenLineDbar` constructs the actual derivative on every analytic open from smooth local representatives. Locality of Fréchet differentiation proves independence of those choices and commutation with restriction. Actual holomorphicity of g and the coordinate changes supplies weighted one-form descent.

`complexFibreLineDbarPresheafHom` is the resulting natural transformation of the actual presheaves. `complexFibreOpenLineDbar_top` proves that, under the explicit top-section comparisons, its top component is exactly the existing `complexFibreGlobalLineDbar`. Thus the sheaf-level carriers retain the previously checked global complex and its cohomology model.

## Proved sheaf gluing on the same carriers

`ComplexFibreLineDescentSheaves` proves both presheaves satisfy the actual sheaf condition. A compatible family is glued chartwise by choosing a cover member containing the underlying physical point. Equality on restricted intersections proves independence of that choice. Locally, the glued coefficient agrees with one member's actual smooth representative on an open chart-target neighborhood, so smoothness follows. Degree-one anti-complex linearity and the genuine weighted pullback law are inherited from the same compatible local data.

Restriction recovery and uniqueness are proved, including empty-cover cases. The main endpoints are

- `complexFibreSmoothLineZeroPresheaf_isSheaf`
- `complexFibreSmoothLineOnePresheaf_isSheaf`
- `complexFibreSmoothLineZeroSheaf`
- `complexFibreSmoothLineOneSheaf`
- `complexFibreSmoothLineZeroSheaf_topEquiv`
- `complexFibreSmoothLineOneSheaf_topEquiv`

The sheaf values are definitionally the existing presheaves. No `IsSheaf` hypothesis or unrelated sheafification replaces the original section data.

## Next comparison

The next steps are the intrinsic holomorphic coefficient sheaf as the kernel and local surjectivity of this actual sheaf differential, using the already checked Cauchy/local-potential construction. Those steps are under construction. Fineness/acyclicity, comparison with algebraic sheaf cohomology, finite-dimensionality, harmonic/Hodge structures, spectral torsion and a Quillen isometry remain separate obligations. No full DRR conclusion is claimed by this checkpoint.
