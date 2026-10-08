# Horizontal CUBE and the S6 complex determinant comparison

Branch: `codex/parshin-ramification`. This iteration continues the relative RR
checkpoint `857fc3a8ab1a71b57aeb57cf19524fdd749e13d6`, on top of
`9cd39520f8d81b7dd5ffe335052889bd476db7d0`.

The new results have two scopes: relative RR for arbitrary finite signed
horizontal divisor presentations, and an actual scalar-extension comparison
for S6's integral two-term determinant transport. Neither result supplies the
absolute Mumford normalization or an analytic Hodge/Quillen isometry.

## Relative RR beyond a single repeated divisor

Implementation: `RequestProject/DRR/HorizontalCube/{Tensor,CrossEffect,Word,RelativeRR}.lean`.
Public entry point: `RequestProject/DRR/HorizontalCube.lean`.

For an actual line sheaf on a projective flat relative curve, write

\[
B(L,M)=\lambda(L\otimes M)\lambda(\mathcal O)
             \lambda(L)^{-1}\lambda(M)^{-1}.
\]

A `HorizontalStep` consists of an actual `RelEffCartierDivisor` and a sign.
A word is realized by tensoring the actual positive and negative divisor
line sheaves. Positive steps contribute the finite-flat restricted norm
\(\operatorname{Norm}_D N\); negative steps contribute its inverse. Insertion
and norm multiplicativity prove

\[
B(H,N)=\prod_i\operatorname{Norm}_{D_i}(N)^{\varepsilon_i},
\qquad
B(H,M\otimes N)=B(H,M)B(H,N).
\]

No CUBE identity is supplied as a hypothesis. The code also proves norm
reciprocity and independence of the product under an actual isomorphism
between the represented line sheaves.

Exact theorem names, in namespace `ArithCoh.DRR.HorizontalCube`:

- `word_cross`, `word_cube`, `word_cube_left`, `word_cube_append`;
- `wordCost_congr`, `word_reciprocity`;
- `cube_of_horizontalPresentation`;
- `relativeRR_of_horizontalPresentation`;
- `relativeRR_tensor_of_horizontalPresentation`;
- `relativeRR_word`, `relativeRR_word_background`.

For an LCI projective flat relative curve over the ring of integers of a
number field, the last theorems combine proved horizontal CUBE with the
existing geometric arithmetic Serre duality theorem to obtain

\[
\lambda(L)^2=\lambda(\mathcal O)^2B(L,L)B(L,\omega)^{-1}.
\]

An arbitrary background line \(N\) is permitted:

\[
\lambda(N\otimes L)^2=
\lambda(N)^2B(L,N)^2B(L,L)B(L,\omega)^{-1}.
\]

`HorizontalPresentation C L` contains only a finite signed word and an actual
sheaf isomorphism from its realized line to \(L\). It contains no RR or CUBE
conclusion. Existence of such a presentation for every line bundle, including
vertical contributions, is not proved here.

These endpoints are equalities in `CommRing.Pic (𝓞 K)`. The package constructs
actual tensor and divisor-factor sheaf isomorphisms along the way, but it does
not upgrade all insertion/pairing identities to coherent determinant-line
maps or prove their pentagon/hexagon diagrams.

## First finite comparison for the analytic handoff

Implementation: `RequestProject/DRR/ComplexComparison/{BaseChange,FiniteCone,Hermitian,ExteriorComparison}.lean`.
Public entry point: `RequestProject/DRR/ComplexComparison.lean`.
All theorem names below are in `ArithCoh.DRR.ComplexComparison`.

Inputs are the actual integral two-term complexes
\(P^0\to P^1\) and \(Q^0\to Q^1\), their four
`IntegralDeterminantData`, an actual chain map \(f\), a proof of
`ArithCoh.IsQuasiIso f`, and an integral `IntegralConeSection f`.
The quasi-isomorphism is over the integral ring and acts bijectively on the
whole kernel and cokernel modules. Equality of generic ranks or a
quasi-isomorphism only after complex base change is insufficient.

For scalar extension, the hypotheses are a commutative ring \(R\), fields
\(K,F\), compatible algebras \(R\to K\to F\), and
`FaithfulSMul R K`. At a complex place take \(F=\mathbf C\); the algebra
structure encodes the chosen embedding. The determinant data include actual
generic-fibre bases and their integral determinant lattices. The coordinate
map

\[
F\otimes_R\Lambda_P\longrightarrow F,
\qquad z\otimes x\longmapsto z\,\sigma(\operatorname{coord}_P x)
\]

is proved bijective, giving `extensionCoordinateIso`. Its invertibility is a
conclusion, not a supplied comparison isomorphism.

Let \(A\) be the matrix obtained by embedding the actual S6 ordered integral
cone splitting in the supplied bases, with middle term ordered as
\(Q^0\oplus P^1\). The finite determinant scalar is

\[
c_F=(-1)^{r_{P^1}(r_{Q^1}+1)}\det A.
\]

`extension_transport_square` proves equality of actual linear maps. Equivalently,
`integral_transport_eq_finite_cone` proves that conjugating
\(T_R\otimes_R F\) by the two constructed coordinate equivalences gives
`finiteConeDetEquiv`, multiplication by \(c_F\). The scalar and phase are
identified before a norm is taken; they are not inferred from a Picard-class
equality.

The finite map satisfies the following proved coherence properties:

- `finiteConeDetEquiv_id`;
- `finiteConeDetEquiv_comp`;
- `finiteConeDetEquiv_homotopy`;
- `finiteConeDetEquiv_section_independent`.

The finite cone here is built from the embedded S6 integral splitting. A
separately constructed analytic finite model must still be connected to this
model by actual comparison maps. The composition and homotopy results make
that next comparison possible without choosing a scalar from a line class.

`ExteriorComparison` also uses the existing `FiniteHermitian` construction.
Its finite term is the actual double scalar extension
\(\mathbf C\otimes_K(K\otimes_R P^i)\), with basis constructed by
`complexTermBasis` from the supplied generic-fibre basis. Its differential
`complexDifferential` is the scalar extension of the actual integral
differential. `integralExteriorCoordinate` constructs the identification with
the actual top-exterior tensor/dual determinant line.
`integral_transport_to_exterior` proves the comparison square as equality of
actual linear equivalences on those lines. The exterior transport uses the
computed cone scalar, including its graded sign.

## Hermitian norm and the remaining torsion comparison

Supply positive definite complex Gram matrices in the four finite **term**
frames, \(G_{P^0},G_{P^1},G_{Q^0},G_{Q^1}\). These are not automatically
cohomology Hodge metrics. With the unsquared determinant-frame norm
\(\sqrt{\det G^0}/\sqrt{\det G^1}\),
`finiteHermitianNorm_log_formula` proves

\[
\begin{aligned}
\log\|T\|={}&\log|\det A|
 +\tfrac12\log\det G_{Q^0}
 -\tfrac12\log\det G_{Q^1}\\
&-\tfrac12\log\det G_{P^0}
 +\tfrac12\log\det G_{P^1}.
\end{aligned}
\]

`finiteHermitianNorm_apply` gives the norm ratio for every coordinate vector.
`integral_transport_hermitian_norm` applies that same ratio directly to every
vector of the complexified integral determinant line. The graded sign has
norm one, and is removed only at this final norm stage. Both degree-one Gram
terms remain present.

Finite-place torsion is retained by constructing the determinant transport
over \(R\) from the full complex before base change. Complexification does
not recover that torsion by itself. This package does **not** prove an
integral cohomology torsion/index formula or introduce analytic torsion as zero.

There is now a finite cohomology transfer theorem.
`cohomology_transport_norm` composes an actual finite cochain determinant map
with the existing `FiniteHermitian.cohomologyDeterminantEquiv` maps, whose
degree-one cohomology is the full quotient by the differential's range.
If the cochain map has a proved norm ratio \(a\), the resulting cohomology
map has ratio

\[
|\tau_Q|\,a\,|\tau_P|^{-1},
\qquad
\tau_P=\det(d_P:\ker(d_P)^\perp\longrightarrow\operatorname{im}(d_P)),
\]

and similarly for \(Q\), computed in orthonormal acyclic frames. The target
factor is a determinant and the source factor its reciprocal.
`cohomology_coordinate_transport_norm` specializes to the computed coordinate
transport and derives \(a=|c|\), so its statement assumes no norm comparison.
Changing from the integral frames to orthonormal frames must still retain the
actual coordinate transition factors; the original embedded frames are not
declared orthonormal. This finite acyclic determinant is not the regularized
analytic torsion of a geometric differential operator.

These finite transfer theorems describe conjugation by the proved cohomology
determinant equivalences. They do not yet identify that conjugate with a
separately normalized determinant of the induced cohomology chain map. That
naturality comparison must keep the S6 graded sign and the finite harmonic
construction's ordinary tensor ordering explicit.

The analytic handoff must provide:

1. Actual finite-model comparison maps for the geometric insertion/Serre
   maps, with the required integral quasi-isomorphism or explicit index
   correction if integrality fails.
2. Actual realization of the geometric Hodge metrics on the finite spaces
   and their cohomology. The finite transfer formula above then keeps the
   acyclic determinant and both \(H^0,H^1\) factors explicit.
3. The Quillen/analytic-torsion correction with its actual normalization and
   sign. It must be composed with the proved map above, rather than inferred
   from the norm of a class-level isomorphism.

## Global Mumford normalization remains independent

`absoluteRR_of_horizontalPresentation_of_mumford` takes the explicit input

\[
\lambda(\mathcal O)^{12}=\kappa\delta.
\]

It is a reduction theorem, not a proof of that input. The existing
`RequestProject/Mumford/GlobalMumford.lean` proves descent once a generic
Mumford map and the correctly normalized integral tensor-power map are
supplied. This iteration does not construct those maps or establish their
local orders. In particular, equality in the Picard group does not determine
the scalar needed for an analytic norm comparison.

## Verification

`RequestProject/DRR/HorizontalCube/KernelAudit.lean` exhaustively checks every
public, private and generated declaration in the eight implementation
modules and collects their transitive axioms. The companion
`.focused-check.txt` and `.verification.json` record the compiler output,
source hashes, audit counts and the shared full-build result.

Final checks passed: **195 declarations in eight implementation modules**,
with only `propext`, `Classical.choice` and `Quot.sound`; focused build
**8,499 jobs**. The frozen shared full build passed **9,602 jobs** and the
source scan passed **1,576 Lean files**. All 1,579 proof/configuration hashes
and the compiler execution chain stayed unchanged during the shared gate.

The shared gate also contained the other chat's unpublished M12 work. Those
files are excluded from this DRR publication. The verification JSON records
that scope and the projected publication fingerprint explicitly, rather than
claiming a separate full build of the projected tree. A static import-closure
check of this package covers 474 project source files, contains no M12 source
files, and has identical hashes in the shared build and publication projection.

Before publication, upstream advanced to `0a820af`. Its additive covariance
commits were merged without conflicts. A separate integration gate passed
**9,606 full-build jobs**, scanned **1,580 Lean files**, and preserved all
1,583 shared proof/configuration hashes. DRR's eleven source hashes and all
unpublished M12 hashes were unchanged. The JSON records this later gate and
the updated publication projection separately from the original shared gate.
The upstream complex-line transition draft remains a documentation patch;
it was not applied or included as a verified source result.
