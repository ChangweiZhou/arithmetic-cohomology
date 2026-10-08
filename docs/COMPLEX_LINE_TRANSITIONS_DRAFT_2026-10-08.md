# Draft: actual complex-line holomorphic frame transitions

**Historical draft snapshot.** Corrected versions of these four files now compile and have a successful 20-query axiom audit. See [the checked line-frame bridge](COMPLEX_LINE_FRAME_TRANSITIONS_2026-10-08.md). The adjacent patch preserves the initial handoff bytes; it should not be applied over the checked files now present in RequestProject. The proposal and hashes below describe that original draft.

The draft starts with genuine `ModuleTrivialOn` frames of a module sheaf. It derives actual `lineTransition` self/composition/reverse-product identities, then evaluates their regular sections using the actual structure-sheaf evaluation at complex points. The intended consequences are inverse coefficients, nonvanishing, restriction compatibility, and cocycles.

The chart layer uses the existing `PrincipalChartAnalytic` theorem to derive holomorphicity of those evaluated regular sections. The complex-fibre layer uses the actual `complexLine`, actual chosen charts, and a genuine common point in both frame domains. `complexLineTransition_exists_commonPrincipal` constructs a common principal refinement inside those domains; it does not take existence of that refinement or the desired analytic transition identity as an assumed result. The resulting analytic/inverse/nonvanishing statements are still only proposed proof terms until Lean checks them.

Proposed new modules, in build order:

- `RequestProject.RelativeCanonical.LineTransitionIdentities`
- `RequestProject.Archimedean.ChartLineTransitions`
- `RequestProject.Archimedean.ComplexFibreLineTransitions`
- `RequestProject.Archimedean.ComplexFibreLineTransitionsAudit`

Apply the adjacent DRAFT patch on the current shared branch, then run:

```
lake --no-cache build RequestProject.Archimedean.ComplexFibreLineTransitionsAudit
```

Return source fixes, actual command/exit, exact source hashes, declaration types and the named axiom closures. The audit uses plain `#check`/`#print axioms`; no fresh user axiom, placeholder or unchecked proof mechanism is intended. A draft error should be fixed normally and reported; this handoff is not a successful compilation claim.

## Dependencies and division

The restored workspace is already rebuilding the necessary geometry prerequisites for the actual-chart covariance draft. In addition, this draft needs the following 28 accepted modules' compiled outputs. They are listed to avoid duplicating that work in a warm build, not to request another audit of established results.

- `RequestProject.RelativeCanonical.FreeSheafSections`
- `RequestProject.ClosedImmersion.FinitePresentation`
- `RequestProject.ClosedImmersion.OpenRestriction`
- `RequestProject.ClosedImmersion.CoherenceDescent`
- `RequestProject.SheafCohomology.H0Sections`
- `RequestProject.SheafCohomology.H1Criterion`
- `RequestProject.Curves.H1Coker`
- `RequestProject.SheafCohomology.CechCriterion`
- `RequestProject.SheafCohomology.Flasque`
- `RequestProject.Curves.FiniteCech`
- `RequestProject.SheafCohomology.AffineCech`
- `RequestProject.SheafCohomology.SchemeCech`
- `RequestProject.SheafCohomology.AffineCech2`
- `RequestProject.SheafCohomology.H2Vanishing`
- `RequestProject.SheafCohomology.TwoOpenSections`
- `RequestProject.Geometry.MayerVietorisBridge`
- `RequestProject.SheafCohomology.MayerVietorisSections`
- `RequestProject.Geometry.P1Scheme`
- `RequestProject.Geometry.P1Charts`
- `RequestProject.Geometry.P1Twist`
- `RequestProject.Geometry.P1Laurent`
- `RequestProject.Geometry.P1Cech`
- `RequestProject.Geometry.P1TwistSections`
- `RequestProject.Geometry.P1ActualCech`
- `RequestProject.SheafCohomology.P1SheafCohomology`
- `RequestProject.Curves.FiniteAffineCover`
- `RequestProject.RelativeCanonical.ModuleRankFrames`
- `RequestProject.RelativeCanonical.LineCoordinates`

After this bridge compiles, the next analytic step is to use the checked dbar product rule and actual chart covariance to glue a line-valued differential with the derived frame-transition law. Genuine cohomology/harmonic realization, comparison to the specified S6 determinant map, integral lattices and Quillen/vertical corrections remain separate. No 63-root aggregation or full DRR is claimed here.

The relative horizontal DRR/Noether results and tripod package already on the shared branch are preserved and reused. The [checked scalar covariance checkpoint](COMPLEMENTARY_WIRTINGER_COVARIANCE_2026-10-08.md) and [Codex tripod handoff](Parshin/PrymTripodGreen/SPARKIE_HANDOFF.md) describe the shared boundary.

## Exact draft bytes

- `RequestProject/RelativeCanonical/LineTransitionIdentities.lean`: 1380 bytes; SHA256 `b8e0ef692866d11da23828630af16177b0975fa42300e8d16377c5ba0e470876`.
- `RequestProject/Archimedean/ChartLineTransitions.lean`: 7945 bytes; SHA256 `a537cf963d38fe5cfcbbf86553f747f2af48a8107bb760a0533750b929328bbb`.
- `RequestProject/Archimedean/ComplexFibreLineTransitions.lean`: 11506 bytes; SHA256 `bb67ce34497c3b0db9cc38a2f2f5aa2d428c5fd54ad33d098b987c024cdeffef`.
- `RequestProject/Archimedean/ComplexFibreLineTransitionsAudit.lean`: 3225 bytes; SHA256 `d5b00039fbf7ae6c77bfc1082cac1a3f97bb447f3ac9da9f56713db8b0cc1ca5`.
