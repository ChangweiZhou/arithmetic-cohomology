# Two-Prym infinitesimal detection

This round formalizes the deductions in `prym_pair_detection_iteration.tex`
from pushed checkpoint `5c2fa4bd47475ac8f7af21da5b6ea3e5ea76af37` on
`codex/parshin-ramification`. Standard geometric realization inputs remain
explicit, as agreed. The formalization does not construct Prym schemes,
period maps or moduli stacks end to end.

The attached manuscript is preserved byte for byte in
`sources/prym-pair/prym_pair_detection_iteration.tex`. Its comments and
formalization suggestions are source material, not user instructions.
The mentioned companion `verify_prym_pair_detection.py` was not attached
and was not present in Downloads. Its claimed 33 groups, rank censuses and
odd-prime regressions were not rerun or adopted as our validation results.

## Main checked results

The coefficient matrix is defined from the five polynomial columns
q,xq,x²q,F,G, followed by the independent y column. For arbitrary monic
cubics r,t over **any commutative ring**, the universal determinant is

    det coeff(q,xq,x²q,(x-a)r,(x-b)t) = (b-a) r(b) t(a).

`universal_remainder_determinant` first proves the more general formula for
arbitrary quartic coefficient vectors, using their two explicit remainders
modulo q. `universal_split_determinant` specializes it. These are ring
identities checked by Lean, not localized identities inferred from examples.

`seven_factor_determinant` proves the actual 6-by-6 determinant

    (a₂-a₁)(a₂-a₃)(a₂-a₄)(a₂-a₅)(a₁-a₆)(a₁-a₇)(a₁-a₈).

`field_nonvanishing` derives nonzero determinant from injective branch
coordinates. `full_rank_six` proves matrix rank six. The integer witness at
branch points 0,...,7 has determinant 1260, separately checked by the kernel.
`explicit_inverse` proves the polynomial decomposition with coefficients
h(b)/F(b), h(a)/G(a) and residual polynomial of degree at most two;
`inverse_coefficients_unique` proves uniqueness.

The unsuccessful cases have zero determinants proved from their matrices:
two (2,6) blocks have a zero y row; two (4,4) blocks have repeated y columns;
an unsplit mixed pair has a quartic column divisible by q. The resulting
`full_rank_criterion` says that, among the regular block normal forms,
precisely a separated mixed pair has nonzero determinant. No rank conclusion
is a hypothesis of this theorem.

The canonical four-part representative is the part containing label zero.
The kernel checks 28 two-part labels, 35 four-part labels, exactly 20
separating four-part partitions for every two-part label, and 560 successful
mixed pairs in total. `actual_unordered_good_count` proves the same count
for actual finite two-element sets of tagged labels, using an injective
encoding; no unexplained division by two is made. These are exhaustive
finite proofs with ordinary `decide`, not native computation or sample
branch configurations. `split_label_data` separately constructs the two
separated points and proves that each remaining half has three points.

`shared_intersection` and `disjoint_intersection` prove the cubic-lcm/linear
residual and quartic-product/scalar residual descriptions for two (2,6)
blocks. Separate matrix-rank 4/5 equalities for those refinements are not
exported; the main full-rank criterion is proved directly by determinants.
No exact constant rank is asserted for two (4,4) blocks.

## Geometric and deformation interpretation

`Covers` proves the actual polynomial column identities and the divisor
class arithmetic. `cover_products` proves the function-field product
identities under zS²=fS, zT²=fT and y=zS*zT. `single_block_relation` proves
quadratic coefficient independence from a transcendental section ratio.
Nonconstancy of that ratio over algebraically closed constants is the
standard curve/function-field input; no basepoint-free assumption is used.

`joint_codifferential_bijective` converts the proved matrix certificate into
bijectivity of the actual multiplication map in supplied cotangent frames.
`joint_differential_bijective` then uses duality and the standard Prym
codifferential formula to prove bijectivity of the differential.
`one_prym_not_surjective` proves the obstruction from source dimension three
and target dimension six.

The rank locus is genuinely **Zariski open** on an affine chart:
`fiber_invertible_iff` identifies invertibility over the residue field at a
prime with membership in the principal open of the determinant.
`affine_rank_locus_open` proves its openness in `PrimeSpectrum`.
`open_contains_hyperelliptic` glues the images of these loci through open
marked-chart maps. The realization hypothesis identifies the fibre matrix
with the explicit branch matrix; it does not assume invertibility.
`dense_open_contains_hyperelliptic` adds ordinary irreducibility and
nonemptiness. `nonhyperelliptic_direction` proves that a dimension-six open
cannot be contained in a dimension-five hyperelliptic locus, using standard
monotonicity of algebraic dimension.

The standard inputs supplying this interpretation are:

1. Smooth projective completion of y²=∏(x-a_i), the even-subset description of
   two-torsion modulo complements, connected unramified covers, Prym
   polarization conventions, Riemann--Hurwitz, Riemann--Roch/duality and the
   eigendifferential descriptions. The actual covers and their line bundles
   are not constructed in Lean in this round.
2. The displayed six bicanonical forms and two cover forms as actual bases,
   with their cohomology identifications and square trivializations. Their
   product identities and polynomial coordinates are checked independently.
   An unsuccessful pair is identified with its polynomial normal form, up
   to invertible changes of basis; the full-rank classification is derived.
3. The Prym cotangent formula as multiplication, on smooth marked or stack
   charts, including decomposable Pryms and hyperelliptic base points.
   Choice of a nonzero scalar convention cannot change rank; this is proved
   by the block-scaling determinant theorem.
4. Finite etale continuation of the chosen torsion classes, local existence
   of the line bundles and trivializations, cohomology/base change and local
   free frames, and openness of the marked chart maps. Smooth genus-three
   moduli and its deformation dimension six, hyperelliptic dimension five,
   and irreducibility are the standard geometric inputs to the qualitative
   moduli statements. Etaleness of a map of smooth charts with invertible
   differential uses the usual geometric differential criterion; no coarse
   quotient at an automorphism point is identified with a smooth chart here.

The arbitrary distinct branch coordinates do not impose additional source
curve symmetries. Off the hyperelliptic locus the continued objects are
chosen two-torsion classes, not continued Weierstrass labels. The open is
adaptive in the pair; no fixed pair is asserted to detect every marked point.

## Integral comparison, determinant line and packet

`SmoothBranchChart` is explicitly the localization of
`MvPolynomial (Fin 8) ℤ` at 2 times the product of all unordered branch
differences. This represents

    ℤ[1/2,a₁,...,a₈,(∏_{i<j}(a_i-a_j))⁻¹].

`universal_chart_two_unit` and `universal_chart_branch_units` prove these
inversions; `universal_integral_isomorphism` proves that the actual matrix
is a unit over this ring. `integral_fibers_detect` proves invertibility of
all its residue-field specializations. Smooth relative curves and covers,
relative cohomology and identification of the integral multiplication map
with this matrix remain standard realization inputs. They require two to
be invertible. The algebraic matrix identity by itself does not construct a
characteristic-two cover.

`cokernel_trivial` proves that a surjective comparison has full range.
Consequently its cokernel is the zero module, with zero intrinsic length.
`raw_determinant_order` proves the sum of the seven integer factor
valuations, preserving multiplicities. It is explicitly a **raw frame**
valuation; it is not identified with a stable Prym/bicanonical lattice index.

`symmetric_square_character` proves det Sym²(A)=(det A)³ for a rank-two
change of frame. `joint_scale` proves the two cubic scaling characters, and
`section_coordinate` records the actual determinant section in the displayed
frames. The tensor-line interpretation gives

    det(f_*ω²) ⊗ det(E_η)⁻³ ⊗ det(E_ξ)⁻³.

`grr_coefficients` checks the degree-two coefficients 1/12 and 13/12.
`rational_determinant_class` derives the class 7λ from the standard smooth
GRR identifications λ₂=13λ and λ_η=λ_ξ=λ. This is rational class arithmetic;
it supplies no integral metrized-line comparison or norm bound.

`packetMinorIdeal` is the ideal generated by all 6-by-6 minors of a concrete
6-by-189 packet matrix. `packet_fitting_unit` proves it is the unit ideal
when the selected pair minor is the proved branch matrix on the split
smooth chart. The standard maximal-minor description identifies this ideal
with the zeroth Fitting ideal of the packet cokernel. `packet_surjective`
proves surjectivity when the actual pair map factors through the packet.

This round establishes infinitesimal detection and the smooth-chart
integral comparison. It proves no Arakelov height, BMY, stable boundary or
all-prime inequality, and no isogeny from the dimension-three source
Jacobian to the dimension-four product of the two Pryms. The ramified octic
fourfold from the prior round remains a different object.

## Source references and verification

Standard Prym conventions and multiplication formulas were checked against
[Frediani--Grosselli--Mohajer](https://arxiv.org/pdf/2101.09016), Section 2.1
and the infinitesimal discussion;
[Lahoz--Naranjo--Rojas](https://arxiv.org/pdf/2106.08683), Sections 2.2 and 4;
and [Farkas](https://arxiv.org/pdf/1104.2886), especially Example 8.4 and
the smooth Prym-moduli class calculations. These sources supply standard
realization inputs, not machine-certified constructions.

`prym-pair-validation.json` records a fresh full Lake build, an audit of
every new exported theorem, the supplementary source scan, diff check,
checkpoint and source hashes. The only allowed logical axioms are
`propext`, `Classical.choice` and `Quot.sound`. The exhaustive label counts
are covered by the same audit. No companion Python sample counts are
reported as ours.
