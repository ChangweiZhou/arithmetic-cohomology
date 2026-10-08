# Relative DRR and arithmetic Noether: handoff, 2026-10-08

Branch: `codex/parshin-ramification`. Parent checkpoint:
`4ec3e956cfbaeed4870fd4f5b047069f0f2a9722`.

This checkpoint proves relative determinant Riemann–Roch in
`CommRing.Pic (𝓞 K)` for repeated positive and negative twists by a finite-flat
horizontal effective Cartier divisor, with any initial line bundle. The
adjunction input is derived from the existing geometric Serre trace and actual
insertion sequences. It also constructs the arithmetic correction line of a
finite collection of node models and proves an exact degree comparison retaining
both the integral and metric defects.

The absolute Mumford normalization, its global geometric realization, and its
metric comparison remain separate obligations. No full arithmetic DRR or
genus-three upper inequality is claimed.

## Imports and exact relative endpoints

```lean
import RequestProject.DRR.HorizontalIteration
import RequestProject.DRR.Noether

#check ArithCoh.DRR.HorizontalIteration.relativeRR_up
#check ArithCoh.DRR.HorizontalIteration.relativeRR_down
#check ArithCoh.DRR.HorizontalIteration.horizontal_adjunction
#check ArithCoh.DRR.HorizontalIteration.curveLambda_arithmeticSerre
```

Both `relativeRR_up` and `relativeRR_down` have precisely these parameters:

```lean
{K : Type} [Field K] [NumberField K]
(C : ArithCoh.RelativeCanonical.LCIProjectiveFlatRelativeCurve K)
(E : ArithCoh.DRR.Divisor.RelEffCartierDivisor C.f)
(N : ArithCoh.DRR.HorizontalIteration.CurveLine
  C.toProjectiveFlatRelativeCurve)
(n : ℕ)
```

There is no extra Serre symmetry, CUBE, DRR equality, or Mumford normalization
hypothesis in these two endpoints. They are not restricted to genus three.

The geometric input structures contain the following data:

- `C` contains a scheme `X`, a flat map to `Spec (𝓞 K)`, a closed embedding into
  projective space over that base, its compatibility with the structure map,
  and the condition that every fiber has topological Krull dimension one.
  Its LCI refinement supplies a codimension and an affine covering by actual
  weakly regular equation lists generating the embedding ideals; the
  codimension is one less than the ambient projective dimension.
- `E` contains an actual closed subscheme, finite and flat over the base,
  whose immersion ideal sheaf is locally rank one.
- `N` contains an actual module sheaf on `X` and a proof that it is locally
  rank one.

These structures contain no determinant identity, cohomology comparison,
Serre trace, or final DRR conclusion as a field. Their definitions are in
`Round4E/ProjectiveCurve.lean`, `RelativeCanonical/LCIAtlas.lean`,
`DRR/Divisor/Insertion.lean`, and `DRR/HorizontalIteration/Geometry.lean`,
under `RequestProject/`.

Write, in the Picard group of the base,

\[
\lambda(N)=\det H^0(X,N)\otimes\det H^1(X,N)^{-1},\quad
r=\operatorname{Norm}_D(N|_D),\quad
s=\operatorname{Norm}_D(\mathcal O(D)|_D),\quad
w=\operatorname{Norm}_D(\omega_{X/S}|_D).
\]

The implementation uses `modDet`, retaining the torsion contribution of the
actual cohomology modules. `selfNorm` is defined as the inverse norm of the
immersion ideal and proved to equal the norm of the constructed positive
twist of the unit line. The canonical line is the existing `omegaAdj C`.

The two conclusions are

\[
\lambda(N(nD))^2=\lambda(N)^2(r^2)^n s^{n^2}(w^{-1})^n,
\]
\[
\lambda(N(-nD))^2=\lambda(N)^2((r^{-1})^2)^n s^{n^2}w^n.
\]

`N(nD)` and `N(-nD)` here are the recursively constructed actual sheaves
`CurveLine.upIter` and `CurveLine.downIter`. The conclusions are Picard-class
equalities; they do not specify a canonical coherent determinant-line map.

## Proof chain and reusable results

All names in this paragraph have namespace
`ArithCoh.DRR.HorizontalIteration`.

| File below `RequestProject/DRR/HorizontalIteration/` | Endpoints and role |
| --- | --- |
| `Geometry.lean` | `lambda_up`, `lambda_down`, `norm_up`, `norm_down`, `restrictDet_eq`, `norm_upUnit`: actual insertion sequences and finite-flat norms give the recurrences. |
| `Iteration.lean` | `lambda_upIter_closed`, `lambda_downIter_closed`, `norm_upIter`, `norm_downIter`, `lambda_up_secondDifference`, `lambda_down_secondDifference`: repeated twists and their quadratic dependence. |
| `Serre.lean` | `commonCech_lambda_eq_curveLambda`, `curveLambda_arithmeticSerre`, `curveNormLine_inverse`, `curveNormLine_arithmeticSerre`: the existing geometric Serre theorem is transported to actual sheaf cohomology and norms. |
| `TensorCancellation.lean` | `tensorCommLineIso`, `tensorAssocLineIso`, `inverseLineIso`, `lineInverseUnitIso`, `lineInverseUpUnitIso`: actual line-sheaf isomorphisms used in the Serre comparison. |
| `RelativeRR.lean` | `lambda_omega`, `horizontal_adjunction`, `lambda_up_squared`, `lambda_down_squared`, `relativeRR_up`, `relativeRR_down`. |

In particular, with `b = baseDet C E = det H⁰(D, O_D)`,
`horizontal_adjunction` proves

\[
b^2=(s w)^{-1}.
\]

It compares the actual positive insertion for `O(D)` with the actual negative
insertion for `ω(-D)` through geometric Serre duality. This removes `b` from
the squared insertion formula. No assumed adjunction equality is passed in.

The tensor isomorphisms above suffice for these comparisons; their full
monoidal coherence and independence of all geometric choices are not claimed.

## The remaining absolute input is exposed

Exact endpoints:

```lean
#check ArithCoh.DRR.HorizontalIteration.absoluteRR_up_of_mumford
#check ArithCoh.DRR.HorizontalIteration.absoluteRR_down_of_mumford
```

In addition to `K`, `C`, `E`, and `n`, they take

```lean
(kappa delta : CommRing.Pic (𝓞 K))
(hmum :
  (unitLine C.toProjectiveFlatRelativeCurve).lambda
    C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta)
```

Thus they prove, respectively,

\[
\lambda(\mathcal O(nD))^{12}
=\kappa\delta\,[s^{n^2}(w^{-1})^n]^6,
\qquad
\lambda(\mathcal O(-nD))^{12}
=\kappa\delta\,[s^{n^2}w^n]^6.
\]

`hmum` is an explicit theorem parameter. This checkpoint does not construct
`kappa` as the global canonical Deligne pairing or prove that normalization.
Already the case `n = 0` requires it. The absence of additional axioms in the
kernel audit does not discharge this mathematical hypothesis.

## Actual node correction and arithmetic Noether ledger

Exact endpoints in `ArithCoh.DRR.Noether`:

```lean
#check ArithCoh.DRR.Noether.cotangentCorrection_degree
#check ArithCoh.DRR.Noether.boundaryCorrection_degree
#check ArithCoh.DRR.Noether.noether_degree_ledger
#check ArithCoh.DRR.Noether.noether_degree_of_integral_comparison
#check ArithCoh.DRR.Noether.noether_degree_of_integral_isometry
```

For a nonzero maximal ideal `P` of `𝓞 K`, an `𝓞 K`-algebra `S`, and a
nonzerodivisor `t ∈ S`, the node model is `xy = t^e`. The additional inputs
make `S/(t)` a finite module over `𝓞 K/P`, with the compatible scalar tower.
The correction exponent is **defined** to be the length over `𝓞 K` of the
actual cokernel of `nodeCanonicalMap` on `NodeOmega S (t^e)`. Existing local
node algebra proves that length is

\[
e\,\dim_{\mathcal O_K/P}(S/(t)).
\]

`cotangentCorrection` uses the actual inverse-ideal lattice with this
exponent and zero logarithmic metric on its generic frame. Its degree is
proved to be that exponent times `log #(𝓞 K/P)`. `boundaryCorrection` tensors
a finite family of these lines and sums these degrees. A global surface has
not yet been identified with this family of charts and its localized
cotangent correction.

For actual `MetrizedFractionalLine K` objects `lambda`, `kappa`, and
`boundary`, and a scalar `c : K` with `c ≠ 0`, `noether_degree_ledger` proves

\[
12\widehat{\deg}\lambda
=\widehat{\deg}\kappa+\widehat{\deg}\mathrm{boundary}
-\mathrm{finiteDefect}
+\sum_{w\mid\infty}\mathrm{mult}(w)\,\mathrm{infiniteDefect}(w).
\]

Here the two defects compare the actual lines
`L = lambda.tensorPower 12` and `M = kappa.tensor boundary`:

\[
\mathrm{finiteDefect}
=\log|N_{K/\mathbf Q}(c)|+\log N(L_{\mathrm{lat}})-\log N(M_{\mathrm{lat}}),
\]
\[
\mathrm{infiniteDefect}(w)
=\log|c|_w+M.\mathrm{logMetric}(w)-L.\mathrm{logMetric}(w).
\]

The proof uses the number-field product formula. The integral-comparison
endpoint additionally requires the actual equality
`spanSingleton c * L.lattice = M.lattice`; it removes only the finite defect.
The integral-isometry endpoint also requires, at every infinite place,
`log (w c) + M.logMetric w = L.logMetric w`. It then proves numerical
Noether. These are comparison adapters for arbitrary actual fractional
lines; the geometric Mumford section and its analytic isometry are not
constructed by these adapters.

## Verification and next obligations

The accompanying `DRR_HORIZONTAL_NOETHER_2026-10-08.verification.json` records
the frozen source hashes, focused build, exhaustive kernel audit, source
scan, and shared full build. `DRR_HORIZONTAL_NOETHER_2026-10-08.focused-check.txt`
contains the compiler's exact endpoint signatures and audit messages from
the focused run. The reproducible focused target is

```sh
lake --no-cache build RequestProject.DRR.HorizontalIteration.KernelAudit
```

The audit enumerates every declaration, including private and generated
declarations, in the six horizontal implementation modules and the two
Noether implementation modules. It requires each declaration to be kernel checked and
checks all transitive axiom dependencies against exactly `propext`,
`Classical.choice`, and `Quot.sound`. The two umbrella imports and audit
driver are not counted as implementation modules. The focused build passed
8,480 Lake jobs; all 152 implementation declarations passed the exhaustive
audit, with exactly the three permitted foundational axioms above. Detailed
counts and build receipts are recorded in the verification file.

For full DRR, the remaining work includes:

1. Extend the horizontal-twist results to general line bundles and the full
   cross-effect/Deligne-pairing construction, with coherent canonical maps
   and the required independence of embeddings and models.
2. Construct the global Mumford normalization and identify its boundary
   line with the global localized cotangent contribution, including the
   passage from actual node charts to the given surface.
3. Produce the integral comparison map and its analytic metric formula.
   The finite lattice defect and Quillen or other norm anomaly must be
   computed rather than omitted from the degree ledger.
4. Instantiate these objects for the intended genus-three Prym family.

The relative calculation substantially reduces the first algebraic task
on the horizontal subgroup. It neither removes the absolute normalization
nor establishes a global one-sided height estimate.
