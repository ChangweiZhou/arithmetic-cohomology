# Faltings (1984), Theorem 1(iii): local diagonal residue normalization — iteration

Date: 2026-10-10. Printed source: Faltings, *Calculus on Arithmetic Surfaces*, Annals 119 (1984), pp. 390, 392–396.

## Precise original construction

- P.390: away from the diagonal, G(P,Q) is the norm at P of the canonical section of O(Q).
- P.392: the residue isomorphism at P from the fibre of omega(P)=omega tensor O(P) to C fixes a UNIQUE metric on omega for which all residues are isometries.
- P.393: Faltings calls g_F=log G; -g_F is the inverse of the positive elliptic operator. The *existing* M5 spectral field called `green` has this opposite/inverse-kernel sign. Therefore the existing `m5OffDiagonalGreenFactor=exp(-G.green)` is correctly signed.
- P.395: the determinant-of-cohomology line lambda(O(D)) has the canonical insertion exact sequence and requires the actual isometry with the metrized quotient O(D)|_P.

If z(P)=0 and the Green metric has the **unproved** nonzero first-order logarithmic coefficient
`c_z(P)=lim_{Q→P} G(P,Q)/|z(Q)| > 0`, then `rho_z=log c_z` is the logarithmic norm of the local tangent fibre frame `z^{-1}`. It is NOT a scalar invariant of P alone: for w=f(z), f(0)=0, f'(0)=a != 0, the derivative quotient tends to a, hence
`c_w=c_z/|a|` and `rho_w=rho_z-log|a|`.

The residue-compatible dualizing frame metric must therefore satisfy `||dz||=exp(-rho_z)`, so `||dw||=|a| ||dz||`, and `||dz|| * ||z^{-1}|| = 1`. This is the local consistency condition, not yet a global geometric line-bundle metric construction.

## Actual new proofs

1. `DiagonalFrameCovariance.lean` reuses the already kernel-checked nonreduced potential and derives the exact **closed form** `H(D)=0.5*<D,log G_off D> + Σ_P n_P(n_P+1)rho_P/2`. For a frame rescaling `rho'_P=rho_P-s_P`, it PROVES `H'(D)-H(D)=-Σ_P n_P(n_P+1)s_P/2` and the existing quotient insertion fibre's log-norm changes by exactly `-(n_P+1)s_P`; no assumed isometry.
2. `GreenDiagonalAsymptotic.lean` proves the Green coefficient transport using **Filter.Tendsto**, allowing nonconstant coordinate unit u(Q) tending to the nonzero transition derivative. It also checks the tangent/cotangent reciprocal residue normalization.
3. `M5ActualChartDiagonalGreen.lean` uses Mathlib's genuine **HasDerivAt slope limit** together with independently checked `ComplexFibreFrameCoordinateDerivatives.lean`. The latter already proves the transition has a nonzero complex derivative for each actual curve-chart overlap. Hence the second chart's Green coefficient normalization follows from ONE starting-chart coefficient limit; the transition derivative is not a new analytical assumption.

## Remaining acceptance gates

1. **Hard analytic gap:** the current `M5ArakelovGreenData` structure packages symmetry, mean-zero and a chosen coefficient-line metric; these alone do not construct a Green distribution with a simple logarithmic singularity **of the correct unit coefficient**. With the M5 inverse-kernel convention, the required local form is `G.green(P,Q) = -log|z(Q)-z(P)| + O(1)` with a well-defined regular part, so `exp(-G.green)/|z|` tends to a positive finite scalar. Merely proving `-c log|z|` for unspecified `c>0` would not supply Faltings's simple zero. `ArakelovGreenSpectralData` still takes spectral kernel convergence and the relevant regularity as data. The positive first-order limit `c_z` needs an independent proof from the original complex-curve Laplacian/Green construction. It must not be asserted from the M5 structure merely by naming it Green.
2. **Actual geometric metric:** connect this limit to the genuinely constructed fibre O(P)|_P and prove the residue isometry and frame-transition equality for the relative dualizing sheaf omega, not just real scalar formulas.
3. **Actual determinant cohomology:** the geometric `DRR/Divisor/CurveInsertionSequence`, `CurveInsertionMaps`, and Mumford finite determinant transports already exist on main, but their independent archimedean metric identification and insertion isometry remain open. Do not define the norm by transporting through the map being claimed isometric.
4. Only then address Faltings Theorem 1(i,ii) theta/Jacobian descent and Theorem 3 actual H0/H1 Haar/torsion Euler characteristic. Hodge height, Noether, positivity, and the other degeneration paper are not advanced by this narrow iteration.

CI: parent numerical/limit branch [run 38089108574](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38089108574); actual-chart extension [run 38089611244](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38089611244). Both MUST be green before merging. Focused build is not full repo build. Selected `#print axioms` and source-policy scan required.
