# The original unit-line Hilbert space is a genuine scalar L2 space

## Scope

This milestone constructs a finite Borel area measure on the actual complex
fibre and identifies the original integrated canonical-unit-line completion
isometrically with the entire scalar `Lp complex 2` for that measure. The original
partition `P` and positive smooth geometric area density `A` remain explicit.
Neither a measure/pairing compatibility equation nor a density/surjectivity
hypothesis is supplied.

## Actual measure and integration

`ComplexFibreGlobalAreaMeasure` defines `mu[P,A]` as the finite sum of the genuine
inverse-chart pushforwards of plane volume, restricted to each chart target and
weighted by the original partition function times `A`.

The inverse charts need only the proved almost-everywhere measurability for those
restricted weighted measures. Their arbitrary off-target values are never
assumed globally measurable. The actual compact coordinate supports give finite
mass. The nonnegative integral theorem proves the literal weighted chart-sum
formula for every measurable nonnegative global function.

`ComplexFibreGlobalAreaIntegral` proves integrability of continuous complex
functions on the actual compact fibre and the corresponding exact Bochner
integral formula. Its hypotheses use the existing topology, compactness and the
Borel sigma-algebra, not an independent scalar measure space.

## Original core, genuine Lp and full density

`ComplexFibreScalarAreaL2` combines that global integral formula with the already
proved canonical-unit mixed-pairing identity. Every original smooth scalar has a
proved `MemLp` certificate and maps to its actual almost-everywhere scalar class.
The original unit-line energy space maps complex-linearly and isometrically into
this genuine L2. The original section norms and pairings are retained literally.

`ComplexFibreScalarAreaL2Density` proves full dense range, rather than replacing
the target by a smooth-closure subtype. Its inputs are the already constructed
real smooth manifold, compactness and Hausdorffness. Uniform manifold smooth
approximation proves density in continuous scalar functions. Manifold
metrizability and finite Borel measure give weak regularity, and the continuous
function Lp density theorem yields density in the entire scalar L2.

`ComplexFibreScalarAreaL2Equivalence` extends the actual core isometry to a
surjective complex-linear isometry from the original line Hilbert completion.
Exact core agreement sends the canonical-unit insertion of each original smooth
scalar to its original a.e. class.

## Relation to Faltings and remaining obligations

The primary source remains G. Faltings, *Calculus on arithmetic surfaces*,
Annals of Mathematics 119 (1984), 387–424,
[DOI 10.2307/2007043](https://doi.org/10.2307/2007043).
The original scan, printed pages 392–394, was visually verified; PDF SHA256
`1b6637e294c1d7de109f1c6180d138e295c66f6768ffd194d5aeac21113623a5`.

The measure here is the genuine geometric `mu[P,A]` attached to the existing
explicit density. It is not yet identified with the source's canonical
probability measure `(i/(2g)) sum omega_j wedge conjugate(omega_j)`. That requires
the actual holomorphic differential space and its orthonormal basis. Proving the
basis density everywhere positive is a further geometric step. Independence of
partition choices is not asserted by the present construction.

The scalar and original line smooth dbar expressions have already been compared,
but their closed graphs and adjoints still require a separate theorem. Thus the
source-normalized local positive operator
`Delta_F = -(1/(2 pi rho)) (partial_xx + partial_yy)` is not yet identified with
the actual closed generator; the factor `2/pi` relative to the existing `T* T`
must be preserved when that comparison is proved. Connectedness is still needed
for the entire zero eigenspace to consist of constants.

The normalized Green inverse, the positive `log|z|` singularity of `log G`, and
the continuous logarithmic regular part are not consequences claimed here.
This is a concrete Hilbert-space identification prerequisite to that construction.

## Verification

The accompanying manifest records exact source hashes, focused local kernel
checks and selected recursive axiom outputs. Checks use Lean 4.28.0 and pinned
Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, one compiler process,
6500 MB and 180 seconds per source with default proof limits. A strict gate
rejects proof-hole diagnostics and nonstandard audit output even if the compiler
exit code is zero. No whole-project build or hosted workflow is claimed.
