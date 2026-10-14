# Jorgenson: current mathematical and validation gaps

As of 2026-10-14 15:08 UTC. Branch: `jorgenson/branch`.
Earlier verified remote proof/publication baseline: [`7c524e8a791e44c8b441d1d7e05dabd2e81c3475`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/7c524e8a791e44c8b441d1d7e05dabd2e81c3475).

This is the authoritative current register; earlier “current”, “next” and publication-hold prose is superseded where it conflicts. The [complete previous register and iteration history](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/7c524e8a791e44c8b441d1d7e05dabd2e81c3475/docs/Jorgenson/REMAINING_GAPS_LIVE.md) remain preserved at that pinned revision. Checked/published work is separated from open mathematical construction, authored-but-unvalidated candidates and operational/publication work. Focused acceptance applies only to exact covered sources, not an entire branch or broad import facade. This status update accompanies the checked six-file positive-heat Mellin convergence publication below; no new Lean, setup, cache or CI work was performed for publication.

## Checked and published; remove from the open queue

- The actual square scalar operator comes from the genuine complex C² differential graph closure, with the constructed complete Fourier basis and original positive spectrum. Its spectral anchor joins the genuine Dirichlet series, regularized zeta and eta determinant: [ForwardSquareGeometricSpectralAnchor.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/7c524e8a791e44c8b441d1d7e05dabd2e81c3475/RequestProject/Jorgenson/ForwardSquareGeometricSpectralAnchor.lean), [ForwardSquareOriginalSpectralDeterminantEtaCore.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/7c524e8a791e44c8b441d1d7e05dabd2e81c3475/RequestProject/Jorgenson/ForwardSquareOriginalSpectralDeterminantEtaCore.lean). The scale is 4π²(m²+n²); the determinant is |eta(i)|⁴. The zero-index theorem concerns the sole zero basis index, not an additional whole-kernel-span theorem.
- General-period quadratic/shifted heat summability, Gaussian/Poisson interchange, the two-stage Poisson and reciprocal theta equation, actual spectral control, the HeatTwoTerm O(t) remainder, WeakFEPair and auxiliary theta Mellin receiver are checked and published. See [ForwardEllipticAreaOneThetaPoissonCore.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/7c524e8a791e44c8b441d1d7e05dabd2e81c3475/RequestProject/Jorgenson/ForwardEllipticAreaOneThetaPoissonCore.lean) and [ForwardEllipticAreaOneThetaMellinCore.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/7c524e8a791e44c8b441d1d7e05dabd2e81c3475/RequestProject/Jorgenson/ForwardEllipticAreaOneThetaMellinCore.lean). Lambda is meromorphic; Lambda-zero is the entire regular part. The checked HasMellin statement is on Re(s)>1.
- Previously completed square/row/eta and source-bound recovery packets are included in baseline `7c524e8a`. Their specific checked scope does not establish the general arbitrary-period endpoint below.

## Newly checked raw heat/Mellin scaling: published

At 2026-10-14 14:31:27 UTC, focused run `actual39169` and ordinary audit3 accepted:

- `SpectralControl.positiveHeatFunction_eq` in `ForwardHeatPositiveFunctionIdentityCore.lean`;
- `originalScalarPositiveHeat_eq_areaTheta` and `originalScalarPositiveHeat_mellin_eq_completed` in `ForwardEllipticAreaOneMellinScalingCore.lean`.

For real a, b>0 and t>0, the actual raw positive heat equals Theta(4πt/b)−1. For complex s with Re(s)>1 its Mellin transform is (4π/b)^(-s) Lambda(s). Audit3 uses only propext, Classical.choice and Quot.sound; source-bound reconciliation covered 51 families/714 artifacts. Capture SHA256: `fa8c241ce634e385fc10727285cb9a87315cadbb6b6db02ca0c0e020aeda9d23`; independent review SHA256: `4940481a869de80aacc6d2dde036134f908263cf107b516a3dfcf57a8e717bf2`.

These two core sources and their exact six-file source/facade/audit/note packet were published at [`17443e2c`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/17443e2c587738892856c2c9ada8d388e1e88dee). See [the positive heat identity Core](../../RequestProject/Jorgenson/ForwardHeatPositiveFunctionIdentityCore.lean), [the raw Mellin scaling Core](../../RequestProject/Jorgenson/ForwardEllipticAreaOneMellinScalingCore.lean) and [the checked-result note](GENERAL_PERIOD_RAW_MELLIN_SCALING_CHECKED_20261014.md). Their two reviewed import-preserving compatibility facades remain explicitly uncompiled. No Gamma division, raw spectral-zeta identity or near-zero continuation follows merely from the two accepted statements.

## Newly checked positive-heat Mellin convergence: published

Focused run `actual31901`, final 2026-10-14 15:05:06 UTC, and ordinary audit5 accepted the five original generic declarations for positive-gap heat decay, positive-heat continuity, the small-time O(t^(-1)) bound, exponential decay at infinity and genuine MellinConvergent on Re(s)>1. All five complete statements and proof bodies are unchanged. The audit reports only propext, Classical.choice and Quot.sound; source-bound reconciliation covered eleven families/154 artifacts. Capture SHA256: `65bf1ed58f348824eb64d2acd64e81a47df52ff993bf1629679f6ffefea8d79d`; independent review SHA256: `822dcfe8bb162af0d1258ea0d5cf69bd779e32dd852e738d6c0c1fbcb7556c23`.

The exact six-file source/facade/audit/note packet is published with this update. See [the positive Mellin convergence Core](../../RequestProject/Jorgenson/ForwardHeatPositiveMellinConvergenceCore.lean) and [the checked-result note](GENERAL_PERIOD_POSITIVE_MELLIN_CONVERGENCE_CHECKED_20261014.md). The three reviewed import-preserving compatibility facades remain explicitly uncompiled. Applying these generic facts to the already checked actual spectral control does not assume inverse-power summability or a two-term expansion. The next authored inverse-power/complex-Dirichlet receiver remains unvalidated.

## Next mathematical/validation joins

1. Attach the actual raw spectral zeta and positive Dirichlet series to the genuine Mellin transform, with the correct Gamma and positive dilation factors. Validate the original arbitrary-period complex Epstein/Dirichlet identification, rather than replacing its value by a supplied premise.
2. Complete/validate the general Epstein finite-part and eta evaluation, using the actual row decomposition, convergence, shifted Fubini/Tannery and Gamma-pole normalization. Existing square and selected row acceptances do not certify this entire arbitrary-period chain.
3. Establish Z_raw(s)=b^s Z_aux(s) in the genuine Dirichlet region and on an actual complex neighborhood of zero through the pole-cleared identity theorem; then derive the raw determinant b²|eta(a+i b)|⁴. A real-line identity or an asserted analytic record is not this continuation.
4. Finish the actual spin geometry: elliptic periods and sign-associated holomorphic lines, cover/quotient L² disintegration, intrinsic C¹/C²/Sobolev Dolbeault operator/domain and Hilbert-adjoint comparison, scalar-versus-4 dbar†dbar scale, canonical Serre/Quillen determinant frame, zero-mode norm and exact 2π factors. Existing authored spin graph/adjoint candidates remain unvalidated except for specifically accepted subresults.
5. Construct the actual elliptic a(1)=0 anchor in the Jorgenson/Faltings/Quillen convention. Scalar eta alone does not establish its canonical frame or metric.

**Normalization invariant:** the raw spectrum remains 4π²/b²*((n−a*m)²+(b*m)²). Probability-normalized quotient L² measure does not rescale this differential operator. “Area-one” theta names here describe an auxiliary analytic normalization only.

## Broader unresolved original-paper targets retained

- J11–J13: proper compact nonseparating genus-two analytic family with glued affine/infinity charts, smoothness/genus; integral symplectic A/B marking and genuine cycle integrals/A-normalized periods; exact Fay/plumbing parameter shift; transported even spin characteristic, actual theta comparison and nonvanishing.
- J14–J15: actual compact plumbed scalar/spin closed operators, uniform heat/collar/low-mode and matched zeta-derivative asymptotics; canonical determinant-of-cohomology/theta line and Quillen curvature/Faltings Green-residue-Serre metric comparison in one common frame.
- J16–J17: genus-zero scalar/spin spectrum with genuine spherical multiplicities and zeta derivatives; genus anchors, one-node recurrence and final Theorems 1.2/3.13/7.4/9.2 and DRR/Deligne–Mumford–Quillen assembly from original-object inputs.

## Validation/publication boundary

Historical source candidates for arbitrary-period, spin and compact-family endpoints are not silently upgraded by narrow checks. Exact checked backlog through raw positive heat/Mellin scaling and the generic positive-heat Mellin convergence prefix is published. The immediate authored inverse-power/complex-Dirichlet receiver remains unvalidated. Aggregate facade/import compatibility and a whole-branch build remain unverified. No new proof execution or publication grant is created by this status refresh.
