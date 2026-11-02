# Checked literal flat-coordinate Fourier modes

One producer and its ordinary-import audit pass Lean 4.28.0 with pinned
Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. All thirteen transitive
axiom reports are standard-only. Two regression examples check the constant
mode and the square-period first mode. Exact sources, compiler records,
logs and genuine no-build audit setup provenance are retained in
`verification/jorgenson-flat-torus-fourier-modes-20261012/`.

The producer differentiates the literal complex plane wave
`exp(2 pi i (u x + v y))` with respect to its real coordinates. It proves
both first partials, the two pure second partials and the mixed partial.
It also proves the unit-translation multipliers and exact periodicity for
integer frequencies.

For real parameters a and b, the defined coordinate differential expression
is `-b^-2 ((a^2+b^2) partial_xx - 2a partial_xy + partial_yy)`. Direct
substitution of those actual derivatives proves the eigenfunction equation
with eigenvalue `4 pi^2 b^-2 ((v-a u)^2 + (b u)^2)`. When b is nonzero,
that eigenvalue is positive for every nonzero real frequency.
The operator is not defined by this eigenvalue. This is the coordinate
expression intended for the metric `|dx + (a+i b)dy|^2`; no geometric
metric identification is included in this receipt.

The first attempt failed only at two periodicity rewrites on unreduced
lambda applications. The accepted repair inserts explicit change targets;
it does not replace or assume the differential calculations.
Both accepted invocations passed under the one-thread, 6,500 MiB,
180-second-per-source limits, with no large or full-branch build.

Quotient descent, a complete actual L2 Fourier-basis comparison, the closed
geometric operator and its domain, and the regularized Kronecker determinant
evaluation remain separate gates. This result does not prove the elliptic
anchor a(1)=0 or any paper endpoint. The historical candidate header is
superseded only at the exact accepted source hash in this receipt.
