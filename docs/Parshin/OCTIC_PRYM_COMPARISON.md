# Octic Prym comparison

This round formalizes deductions from `octic_prym_comparison_iteration.tex`
on `codex/parshin-ramification`, based on pushed checkpoint
`1e8b77317afec5ee9b6ef2039ffb5c2bc10d4dc0`. It follows the agreed strategy:
standard geometric and analytic realization inputs are explicit hypotheses;
the deductions below are Lean proofs. This is not an end-to-end construction
of stable curves, Pryms, integral models or Faltings heights in Lean.

The manuscript is preserved byte for byte in
`sources/octic-prym/octic_prym_comparison_iteration.tex`. Its comments and its
suggested workflow were treated as source material, not user instructions.
Its referenced `verify_octic_prym_comparison.py` was not supplied with this
request and was not present at the corresponding Downloads path. We do not
claim to have reproduced its stated 52 groups or sample counts.

## Main conclusions

For a primitive integer pair u,v with v>0 and u distinct from 0,v, put
M=max(|u|,v), H=log M and B=u v (u-v). From the local realization data on
one fixed common comparison model, `uniform_formulas` proves fixed
nonnegative constants with

- |hP-H/4| ≤ CP;
- |Δ0-log|B|| ≤ CD;
- 0 ≤ Δ1 ≤ C1.

`uniform_relative` derives, with one fixed nonnegative constant C,

    Δ0/12-C ≤ hP ≤ Δ0/8+C,
    (Δ0+Δ1)/12-C ≤ hP ≤ (Δ0+Δ1)/8+C.

`realized_endpoints` proves the literal liminf 1/12 and limsup 1/8, in the
filter of all primitive rational parameters with H tending to infinity,
for both discriminant conventions. `sharp_coefficients` excludes a smaller
upper coefficient and a larger lower coefficient even with arbitrary fixed
additive constants. These are actual filter-limit theorems, not conclusions
from finite numerical samples.

The explicit sequences are shifted to start with valid parameters for every
natural index: t=n+2 and t=(n+1)/(2n+3). The latter's primitivity is proved
by the Bezout coefficients (-2,1). Both are cofinal in H. The denominator
tends to infinity along each sequence; the global properness bound makes it
eventually positive in the entire height filter.

`exact_residual` proves the bounded remainder for
hP-Δ0/8-(1/8)log(M²/|B|). `adelic_identity` proves the bounded remainder for
hP-(Δ0+log(M³/|B|))/12. `proximity_lower` proves that this proximity is bounded
below by -log 2. `realized_compact` proves hP=Δ0/12+O(1) on any compact
continuous real parameter space avoiding 0 and 1, with infinity excluded by
its real-valued parameter map.

## Proof map

| Module | Checked deduction |
| --- | --- |
| `Geometry` | Old-equation substitution, inverse rational transformations, inner and reciprocal equation changes, quotient node squares, Riemann--Hurwitz numerical identities, enumeration of regular differential orders, odd-character preservation, frame and ramification orders, specified divisor coefficients, source boundary polynomial. |
| `Graph` | Boundary of the oriented two-vertex graph is the augmentation map; periodic eigenvectors obey the character-period restriction; faithful characters cannot factor through a proper quotient; displayed character indices have the required common factor. For the actual two-edge graph, the entire kernel is explicitly v=(c,-c), the generator acts by -1, its fourth power acts identically, and the anti-invariant projection is zero. |
| `Frames` | Actual diagonal determinant multiplier r⁴, unimodular at-one basis change, zero node residues, odd annulus period zero, linear independence from special restrictions, full divisor of the specified section, fourth-power line identity via the divisor-to-line map. |
| `Isogeny` | Splitting kernel identified with source two-torsion, explicit equivalence, cardinality 64 from the standard genus-three torsion-cardinality input. |
| `Comparison` | Fixed finite vertical cost; normalization by ramification/residue degrees; all-prime comparisons; compact positive corrected metric gives a uniform logarithmic bound; degree-64 isogeny gives 3 log 2; quotient-line arithmetic degree gives H/4 and a bounded remainder. |
| `Arithmetic` | B≠0 and universal M²/2 ≤ |B| ≤ 2M³, proved by exhaustive sign/order cases on integers; logarithmic size bounds. Coprimality is unnecessary for this elementary inequality. |
| `Closing` | Both relative bounds, full-discriminant version, properness, exact residual, adelic identity, compact comparison. |
| `Compact` | Exact relation between 3H-log|B| and the continuous real boundary correction; compactness yields its uniform bound. |
| `Endpoints` | Primitive attaining sequences, logarithmic offsets and divergence, ratio limits, literal family endpoints, exclusion of improved coefficients. |
| `Results` | Combines the local finite data, compact metric and standard height functoriality into the uniform formulas and final relative/endpoint/compact results. |

The generalized Fourier direct-sum decomposition for arbitrary d is not
exported as a separate equivalence. Its faithful-character obstruction is
proved in two forms, and the complete representation of the actual d=2
collision used here is explicitly computed.

## Standard realization boundary

`Realization W X` records local data, not a final Prym-height bound. Its
fields are finite-place sets, ramification and residue weights with their
degree identities, local orders and fixed finitely supported vertical costs,
a continuous positive corrected metric on a complete compact space, its
specialization points, arithmetic degree of the specified fourth-power
comparison, and the two standard isogeny-height inequalities. All source
relative inequalities and limits are theorem conclusions.

The geometric interpretation still requires the following named standard
inputs, together with the explicit local identifications in the manuscript:

1. Smooth projective normalization, the cyclic-cover eigendifferential
   description and branch valuations, Riemann--Hurwitz, the connected
   ramified norm kernel, pullback/norm functoriality, complementary tangent
   spaces and the two-torsion cardinality for the genus-three Jacobian.
   `splittingKernelEquiv` computes the resulting kernel; existence of the
   abelian-variety isogeny remains a realization input.
2. Tame admissible-cover normalization at odd-prime collisions, actual stable
   dualizing lattices, the component restrictions of the displayed forms,
   cohomology and base change and Nakayama, and the extension at 0,1,infinity
   on the fixed ramification-eight cover. Scalar equations and determinant
   orders are checked; scheme-theoretic gluing is not constructed here.
3. Divisor-of-section and line-bundle functoriality. `fourth_power_line`
   derives the line identity from the computed full section divisor and
   principal divisor triviality. It uses no equality-of-degrees shortcut.
   The divisor-to-line map must be instantiated by actual line bundles.
4. The semistable Picard/Neron interpretation of graph and component parts;
   zero-residue Hodge/plumbing extension; positive-definite limiting
   component Gram forms; orthogonal invariant/odd splitting and its fixed
   degree-two metric factor. The analytic extension of the corrected metric
   is a standard input, not a theorem about Hodge integrals in this round.
   Compactness only follows after that extension has been supplied.
5. One fixed proper normal common integral comparison model carrying both
   stable families and their integral determinant quotient. The comparison
   is defined over the entire characteristic-zero fiber, so its discrepancy
   has finitely supported vertical coefficients. The normal Cartier
   coefficient criterion and positivity of trait pullback are standard
   inputs to the earlier `AllPrime.vertical_domination` and `trait_bound`
   proofs. Their consequences supply the local cost hypotheses here.
6. Boundary Cartier-pair identification, including its section, from the
   two quotient nodes at each boundary; arithmetic line-degree formula,
   heights on O(1), Faltings additivity and degree-64 isogeny inequalities.
   The integral comparison includes prime two via vertical costs. The tame
   local charts are not asserted in residue characteristic two.

The finite comparison sums all prime multiplicities and divides by the
extension degree using the ramification-residue degree identities. The fixed
cost depends on the model; it does not grow with the specialization or the
chosen stable-reduction extension. No numerical value of that cost is given.

The actual determinant quotient is used integrally. This round does not
assume an integral odd-eigenspace splitting by division by two at prime two.
The source boundary is that of the varying quartic quotient C_t, not the
Prym's toric degeneration and not the fixed Fermat parameter curve.

## Scope of the number-theoretic conclusion

The result is for rational parameters in this special cyclic family. It uses
the full product |u v (u-v)|, not its radical. It does not prove a conductor
bound, effective Shafarevich bound, a general genus-three comparison or an
improvement to the previous Ciani BMY coefficient. The zero primitive graph
projection is proved; a bound for the entire height is obtained by the
independent Hodge-line and integer-product computations.

## Sources checked for standard inputs

- [Eskin--Kontsevich--Zorich, cyclic-cover Hodge degrees](https://arxiv.org/pdf/1007.5330), Theorem 1 and Remark 1. Calibration only; not used as a substitute for the specified section.
- [Frediani--Grosselli--Mohajer, ramified Prym conventions](https://arxiv.org/abs/2101.09016), Section 2.1.
- [von Kanel--Kret, Faltings-height isogeny comparison](https://arxiv.org/pdf/2307.06944), Section 7.3.1, equation (7.11).
- [Edidin--Hassett--Kresch--Vistoli, finite covers](https://arxiv.org/pdf/math/9905049), Theorem 2.7; applied with the hypotheses required by the stable-moduli realization.
- [Stacks Project, stable-moduli properness](https://stacks.math.columbia.edu/tag/0E9C), Theorem 109.25.3.

## Validation

See `octic-prym-validation.json` for the parent checkpoint, source hashes,
fresh build and audit records. The audit requests every new theorem in the
modules above, plus the reused vertical, normalization and asymptotic
lemmas. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
Source scanning supplements Lean checking; it does not certify the standard
geometric realization inputs.
