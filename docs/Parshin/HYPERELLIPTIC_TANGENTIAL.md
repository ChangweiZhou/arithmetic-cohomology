# Hyperelliptic tangential iteration

This round extends the previously pushed transition round at `54638c79b3d030dda3061e08708ca43d58e01f5d`. It follows the agreed strategy: prove deductions from explicit standard realization inputs, while deferring end-to-end algebraic geometry and Arakelov foundations. The attachments are preserved as source material, not instructions.

The public entry point is `RequestProject.Parshin.Tangential`, also exported by `RequestProject.Parshin`.

## Main result

For primitive parameters `s=u/v`, `a=m/n` with `v,n>0`, `u≠0`, `|s|≤1/4`, `|a|≤1`, put

```
P = (nv²−(m+2n)u²)(nv²−(m−2n)u²)
G = n(m²−4n²)
E = log|G|.
```

`band_estimates` derives both

```
|e − (Δ₀+Δ₁)/2 + (2/3)log n| ≤ K E + C
Hyp + log|s|⁻¹ ≤ Δ₀/8 + K' E + C' − (1/2)log n.
```

Here `K=c₀/6+(5/2)c₁+(4/3)cH` and `C=C₀/6+(5/2)C₁+(4/3)CH+CΦ+(log 2)/3`. The constants are computed from horizontal discrepancy coefficients, normalized vertical budgets, and the corrected metric bound. The final estimates are conclusions, not fields in a realization record.

`uniform_band` obtains a single constant for all parameter pairs from continuous, nonvanishing metric data on one compact smooth chart and common local comparison budgets. `cost_log` proves the exact identity

```
E = 3 log n + log(4−a²),
3 log n + log 3 ≤ E ≤ 3 log n + log 4.
```

Consequently `band_height_estimate` bounds `e` by `Δfin/2 + 3K h(a) + C + K log 4`, with `h(a)=log n` on the band. `finite_contact_height` gives the analogous deduction for `Hyp`. The exact denominator offset is retained before the height cost is absorbed into the displayed error. The work does not prove absorption of tangential height into the discriminant or a general BMY inequality.

## Proof map

| Module | Checked deductions |
|---|---|
| `Chart` | Actual five-parameter conic restriction; weighted elimination; four GL₂ infinitesimal orbit directions; determinant and injectivity of the nine-column tangent matrix in its stated reordered basis; surjectivity and exact six-dimensional restriction kernel; explicit lift decomposition and descent; residue Jacobian, uniform residue transition and determinant-frame factor `s³`. |
| `Initial` | Smooth normal order `28ν` from local frame/multiplication identities; dense-specialization coefficient vanishing; universal polynomial factorization after `S=s²`; square completion; power and scalar calibration; integral polynomial identity transfer; composed `universal_initial`; stable modular coefficient `−s²B²`. |
| `Geometry` | Actual Ciani coordinate substitution, matrix determinant and cofactors; normalization of the supplied Ciani discriminant expression; residual slice polynomial and central coefficient; recovery of the preceding transverse formula; reciprocal coordinate identity; separation of the two finite boundary divisors; simple octic-root test; actual finite-node Hessian entries over arbitrary commutative rings and nondegeneracy over fields of characteristic other than two. |
| `Arithmetic` | Integer polynomial expansions, bidegrees and tangential divisor degree; exact rational specialization and logarithmic factorization; rational-band shape bounds `13/16 ≤ R ≤ 19/16`; logarithmic bounds; height and normal proximity. |
| `Metric` | Corrected metric identity; continuity and uniform boundedness on one compact parameter space, allowing all five tangential variables; central value; the remaining general-chart target identity. |
| `Finite` | All-prime local comparison data; normalized global logarithmic comparisons with horizontal cost `log|G|`; nonnegativity; actual boundary-pair logarithm; parameter domain and nonvanishing. |
| `Closing`, `Results` | Exact relative and contact identities; explicit error aggregation; height-cost deductions; assembly from actual local comparison records; uniformity from common model budgets and compact metric data. |
| `Mixed`, `Valuations` | Splitting into two conics at `a=2`; actual eliminated equation; tangential derivative `1`; Hessian determinant `−64y⁶` at `y⁴+1=0`, over general rings; odd-characteristic nondegeneracy; graph genus and canonical-order bookkeeping; actual discriminant valuation `28vₚ(s)+4vₚ(b)` for every odd prime with `p|s,b`, `s,b≠0`. No finite grid is used in that proof. |
| `Asymptotics` | Primitive sequence `u=k+1,v=8u+1`, its rational band and logarithmic divergence; fixed-fiber endpoint `e/Δfin→1/2` from the previously derived bounded relative error and degree-eight boundary growth; exclusion of every smaller leading coefficient. |

The existing Horikawa canonical-ring image, multiplication diagonalization, determinant and order theorems are reused and included in the new audit. They apply independently of the tangential quartic coefficients.

## Explicit realization inputs and limits

1. **Moduli and stable models.** Interpreting the tangent matrix as an étale stack chart, adjunction bases as saturated Hodge lattices, and the node equations as stable boundary Cartier pairs remains a geometric input. The finite scheme cover, stable reduction and common proper normal comparison model have not been constructed in Lean. There is no assertion that the coarse coordinate `s²` is an étale chart.
2. **Universal discriminant identification.** `universal_initial` constructs the residual polynomial from a coefficient polynomial `T`, rather than assuming an already factored residual polynomial with its desired constant. Its inputs explicitly include dense good-branch specialization, order vanishing, leading lift invariance, the irreducible reduced binary-discriminant support/power and homogeneous-degree certificate, and one calibration. Restriction descent, factorization, exponent one and scalar `2¹²` are then proved. The actual fifteen-variable plane resultant, formal congruence producing lift invariance, and the UFD/Nullstellensatz support certificate are not constructed in this round. `integral_identity_transfer` proves the injective transfer step; it does not independently instantiate the integral universal resultant. The source's universal identity therefore remains conditional on these named realization certificates.
3. **Discriminant normalization.** The definitions `octicDisc` and `planeDisc` are the explicit formulas, not new implementations of a universal discriminant operator. `ciani_discriminant` proves their relation to the standard Ciani formula. Identifying that expression with the geometric normalized discriminant is a standard input; the companion script independently checks the explicit binary resultant.
4. **Modular and metric inputs.** The integral modular divisor identity, Klein's normalization, Noether identity, smooth-family continuity of the Faltings delta invariant, continuous positive Gram determinant and nonvanishing residual are inputs. Compactness proves the corrected bound. Neither a final corrected bound nor the arithmetic closing inequality is assumed. A real scalar residual models the modulus data used in the estimate; this is not a constructed holomorphic family.
5. **Finite comparison support.** `HorizontalData` requires the trait bound on a common model with horizontal support in `a=2,−2,∞`, and vertical contributions. Existing mixed-divisor and normalized comparison theorems derive the global estimate. Prime sets cover both numerator and bad-divisor factors; the normalization uses the ramification/residue degree identity, so extension degrees cancel. `uniform_band` requires common horizontal coefficients and uniformly bounded vertical budgets; it does not hide them in an unspecified varying-family constant.
6. **Sharpness and mixed scope.** The endpoint theorem is a deduction for a fixed tangential fiber once its finite comparison and metric errors give bounded boundary growth and relative error. It does not construct a global moduli realization for the primitive sequence. The mixed calculation proves algebraic smoothing and arbitrary-rate finite valuations, not a multiboundary metric continuity theorem. Characteristic two is retained in the global vertical budget, and excluded from the odd-prime local normal forms.

These are function/theorem parameters, not added Lean axioms. The receipt audit certifies the proofs with those parameters; it does not establish that all geometric realization inputs hold for an actual arithmetic surface.

Primary sources inspected for the standard algebraic/model inputs include [Lachaud–Ritzenthaler–Zykin, Jacobians among abelian threefolds](https://arxiv.org/pdf/0802.4017), for discriminant/modular normalization, and [Lercier–Liu–Lorenzo García–Ritzenthaler, reduction of plane quartics](https://arxiv.org/pdf/1906.00795), Proposition 1.3, for the weighted good hyperelliptic reduction model. The exact scope of the unconstructed certificates is listed above.

## Verification

The original Python companion was executed with Python 3 and SymPy 1.14.0 in a temporary environment. All **55 exact check groups** and **4,560 rational-grid specializations** passed. Its output is preserved in `tangential-python.log`. Those calculations supplement Lean; they do not certify the geometric inputs or the universal resultant.

`Tangential/Audit.lean` contains **87 matching, passing receipts** for every new theorem and four reused canonical multiplication results. The full `lake build` passed with **8,752 jobs**, and the whole-project proof-source scan passed for **726 files**. The full build, fresh receipt audit, whole-project proof-source scan, source hashes and preserved attachment hashes are recorded in `tangential-validation.json`. No push is part of this formalization request.
