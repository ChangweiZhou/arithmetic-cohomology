# Prym kernel comparison: verified core and remaining geometry

This package formalizes the new kernel comparison mechanism in
`/Users/pencilbard/Downloads/prym_kernel_comparison_iteration.tex` against Lean 4.28.0.
It does not prove a theorem on all stable genus-three curves. It does not assume
Faltings, GRR, or an arithmetic upper bound as new axioms.

The umbrella is `RequestProject/Parshin/PrymKernelComparison.lean`.
All declarations are in `ArithCoh.Parshin.PrymKernelComparison`.

## What is proved from actual objects

For linear maps B : P → F and C : W → F over a commutative ring, the package
constructs M(p,w)=B(p)+C(w), its actual kernel K, and p : K → W.
It proves the exact sequence

    0 → K → W → F/im B → F/im M → 0

when B is injective. Exactness and surjectivity of the last map need no
Dedekind hypothesis. No saturation is applied to im M.
`projectionCokernelEquiv` identifies W/im p with the image of im M in F/im B,
the embedded realization of (im M)/(im B).
`detector_length_eq_packet_add_projection` proves

    length(F/im B) = length(F/im M) + length(W/im p).

Lengths here are extended naturals; no subtraction of infinite lengths occurs.

Over a DVR, `quotient_length_smith` uses the actual PID quotient decomposition
into principal quotients and the previously proved uniformizer length theorem.
`smith_inclusion_matrix` identifies the actual inclusion matrix in Smith bases.
`determinant_order_basis_independent` proves invariance under integral basis
changes. `cokernel_length_eq_det_order` consequently computes the length of the
cokernel of an actual injective square map in arbitrary integral bases.
`finite_kernel_determinant_comparison` proves

    v(det B) = length(F/im M) + v(det p)

for actual bases of P,F and K,W of the matching ranks. The existence of stable
geometric lattices and these bases for a family of curves is not part of this
theorem. This package does not add a general maximal-minor/Fitting-ideal length
identification: its full-packet defect in this equation is actual cokernel length.

For arbitrary positive definite Hermitian matrices HP and HW, with B invertible,
the package proves, with T=B⁻¹C,

    HK = HW + Tᴴ HP T,
    QM = B HP⁻¹ Bᴴ + C HW⁻¹ Cᴴ,
    QB = B HP⁻¹ Bᴴ,
    det QM / det QB = det HK / det HW.

`graphGram_pullback` derives HK by pulling back the prescribed orthogonal source
metric along (-T,1). `kernelGraphEquiv` constructs the actual kernel graph when B
is a linear equivalence. `kernel_frame_pullback` allows arbitrary further kernel
frame changes. The source metrics are not replaced by identity matrices.

`quotient_energy_isLeast` proves that (A H⁻¹ Aᴴ)⁻¹ is the actual quotient Gram:
the explicitly constructed lift maps to the specified target, satisfies the
normal equation, is orthogonal to the kernel, and minimizes the positive
quadratic energy over all lifts. Thus the quotient metric is not assigned the
formula that the theorem was intended to prove.

`one_le_det_identity_add` proves determinant expansion by spectral diagonalization.
`det_le_det_add_posSemidef` whitens the original metric using its positive square
factor and proves determinant monotonicity. The determinant projection norm in
Gram coordinates is sqrt(det HW / det HK). The package proves its positivity,
its bound by one, and

    ½ log(det QM / det QB) = -log ||det p|| ≥ 0.

Here determinant norms are Gram-coordinate formulas. A coordinate-free functor
of metrized determinant lines over an arithmetic base has not been constructed.

The scalar regression M=[a,1] is an actual map: the kernel contains (-1,a), the
packet is surjective, the projection image is (a), and over a DVR its cokernel
length is v(a). It is not merely an assigned tuple of indices.

## Conditional consequences and normalization checks

`Ledger.lean` proves additivity/nonnegativity of a specified numerical section
ledger. It does not identify that ledger with the arithmetic degree of a
constructed adelic line bundle. The genus-three class ledger explicitly assumes
the input bundle classes; it does not prove GRR or construct the universal packet.

The three arithmetic RR equalities are explicit hypotheses of
`pair_RR_expansion` and `pair_metric_converter`. Their conclusions retain both
vertical twist corrections, the convention-dependent constant, all metric
corrections, and the two-block unsquared symmetric-tensor log 2 correction.
The latter correction is an explicit input to this ledger; the symmetric-square
Gram construction was proved in the earlier boundary analytic package.

`kernel_degree_converter` and `degree_test_iff` prove the corrected numerical
converter under the RR equality and determinant degree factorization inputs.
`nonnegative_gain_insufficient` proves that nonnegativity of the gain alone
supplies no upper budget on the total degree. These are not an arithmetic
inequality for curves.

`branch_node_coordinate` proves UV=-t²/4 from y²=x(x-t).
`node_log_parameter` proves its exact logarithmic parameter conversion for real
t. The δ/6 and δ/12 bounded-remainder lemmas retain the two analytic estimates
as hypotheses. They distinguish full cancellation at δ/6 from the residual
½ log L at δ/12. No Faltings delta asymptotic or Faltings/Quillen spectral comparison
is obtained by citation or included as an axiom.

## What remains unformalized

1. Projective determinant lines over Dedekind bases, their canonical isometry,
   section factorization, and their genuine adelic arithmetic degrees.
2. Universal or stable Prym direct images, base change, integral Hodge lattices,
   surjectivity loci, and the geometric GRR class identifications on moduli.
3. Arithmetic Deligne–Riemann–Roch and its analytic metric comparison, including
   convention-dependent constants and spectral torsion. These are explicit
   dependencies of the conditional ledger, not established results here.
4. The printed Faltings/Jorgenson analytic assertions and their application to
   arbitrary complex plumbing families; the real coordinate calculation and
   conditional error propagation do not prove these assertions.
5. The attachment's reported 48 random kernels, 7 packet specializations, and
   seven-cluster numerical indices. The mentioned verification script was not
   supplied with this attachment and these computations are not certified here.

The new mechanism helps identify the omitted global term and proves its local
algebra and Hermitian metric content. It does not remove the need to construct
the geometric objects or to prove a global upper bound.

## Validation

The package has **67 theorems and 16 definitions in 9 proof modules**.
Its audit requests all **83** authored declarations. The targeted build includes
their imported dependencies, not every unrelated repository target.
`PRYM_KERNEL_COMPARISON.validation.json` records the completed build, source scan,
axiom receipt check, and SHA-256 hashes. Only `propext`, `Classical.choice`, and
`Quot.sound` are allowed in the receipts.

Reproduce with:

    lake build RequestProject.Parshin.PrymKernelComparison RequestProject.Parshin.PrymKernelComparison.Audit
    lake env lean RequestProject/Parshin/PrymKernelComparison/Audit.lean
    python3 scripts/check_source.py
    python3 scripts/check_axioms.py RequestProject/Parshin/PrymKernelComparison/Audit.lean docs/Parshin/PRYM_KERNEL_COMPARISON.axioms.log
