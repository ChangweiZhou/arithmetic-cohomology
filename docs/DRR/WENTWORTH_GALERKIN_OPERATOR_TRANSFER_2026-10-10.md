# Wentworth Proposition 3.5: actual finite operator identity (non-diagonal exterior P)

Date: 2026-10-10.
Base: `main@44e405afa5aaa939ffa5c1665bed42f44e941a04`.

## Primary-source target

R. Wentworth, *Precise Constants in Bosonization Formulas on Riemann Surfaces I*, CMP 282 (2008), pp. 343–345, Lemmas 3.3–3.4 and Proposition 3.5, especially the two displayed Fourier equations:

    E_R(eps) = U^+_eps - V^(-1) U^-_eps P_R(1),
    -eps P_R(eps) E_R(eps) = V U^-_eps - U^+_eps P_R(1),

and the operator-valued consequence

    eps P_R(eps) = -V (T_eps)^(-1)
                       + V (U^-_eps)^(-1) E_R(eps)^(-1).

Unlike a scalar elimination, the rightmost E inverse **cannot be commuted past** the diagonal V and U^- if the exterior boundary map P mixes frequencies.

In the real positive-frequency basis, write
\(t=\log(1/\varepsilon)>0\), \(w_i>0\),
\(c_i=\cosh(w_i t)\), \(s_i=\sinh(w_i t)\). Then the actual
finite harmonic continuation already on main is

    (E f)_i = c_i f_i + s_i/w_i (P f)_i,

and its radial velocity is

    (N f)_i = w_i s_i f_i + c_i (P f)_i.

Both are linear operators even when P mixes Fourier components.

The new code proves the **noncommutative operator identity**

    N E^(-1) = diag(w_i c_i/s_i)
                         - diag(w_i/s_i) E^(-1).

The signed Wentworth form is recovered by
\(T_i^{-1}=-c_i/s_i\), \((U^-_i)^{-1}=-1/s_i\),
and \(V_i=w_i\), in this paired real basis. In particular, no
assumption \([P,V]=0\) or modewise scalar P eigenvalues occurs.

## Moving-main reconciliation (verified)

While the operator proof was being checked, `main` advanced to
[`a3b00ad`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/a3b00ad655928705884d244f8e3803e9c52c8a02),
merging the independent Faltings arithmetic/degeneration graph formalization.
That commit adds the `RequestProject/Faltings/**` hierarchy, its audit,
a Faltings workflow and handoff; its GitHub diff does not modify the
`RequestProject/Archimedean/Wentworth*` modules. Consequently the new
operator proof does not port, restate, or duplicate the checked 25 Faltings
theorems. When PR #17 is integrated, both developments must be retained.
The current branch was created from `44e405a`; its focused CI is a check
of that precise source closure, not an assertion of a fresh all-repository
build on the moving merged tree.

## Reuse map and non-duplication

- `WentworthFourierJump.lean`: the prior scalar Fourier elimination and \(U^\pm\) Wronskian (not recopied).
- `WentworthHarmonicFiniteEnergy.lean`: *actual* finite flux derivative, monotonicity and exterior Green-energy propagation.
- `WentworthHarmonicFiniteGalerkin.lean`: actual \(\cosh/\sinh\) harmonic-mode functions and their derivative theorem.
- `WentworthHarmonicGalerkinInverse.lean`: finite mixed-mode operator E, kernel injectivity, inverse and inverse contraction, proven from the explicit `GreenPositive` initial quadratic form.
- `WentworthFourierTraceBound.lean` and `WentworthFourierTransferTraceBound.lean`: separate signed-mode \(\ell^1\) series bounds already kernel-checked on main.
- Claude's and other Codex DRR spectral/Mumford work does not intersect this boundary construction; do not import unverified draft branches.

## New code and acceptance gates

`RequestProject/Archimedean/WentworthGalerkinNeumann.lean`:
- `finiteHarmonicNeumannLinear` is defined from the literal radial derivative of E;
- `finiteHarmonic_neumann_transfer` is deduced using \(\cosh^2-\sinh^2=1\);
- `finiteHarmonicInteriorNeumannLinear` is constructed as \(N\circ E^{-1}\);
- its Green pairing is proved nonnegative from the *already checked flux monotonicity*, rather than assumed.

`RequestProject/Archimedean/WentworthGalerkinTransferIdentity.lean`:
- positivity of \(\sinh(w_i t)\) for \(w_i,t>0\);
- the exact inner Neumann ratio using E's existing inverse;
- operator equality, not merely equality of diagonal scalars;
- final exact Wentworth sign and ordering of \(V,T^{-1},(U^-)^{-1},E^{-1}\).

`RequestProject/Archimedean/WentworthGalerkinOperatorAudit.lean` prints eight recursive axiom receipts. The branch-scoped workflow builds the audit under pinned Lean 4.28.0/Mathlib. **Kernel-checked.** [GitHub Actions focused build 38073555916](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38073555916) passed on executable Lean source checkpoint `0a1fe6c0d36e5e9b1a3172fb37e154d16d2fcf34`. The workflow compiled 3,112 Lake jobs, including both new theorem modules and the axiom audit. All 8 audited endpoints depend only on `propext`, `Classical.choice`, and `Quot.sound`; no extra axioms or `sorryAx` appear in the reported closures. Initial failed runs exposed only parser/elaboration or over-specified proof-normalization steps, corrected without changing statements. No fresh full-repository build or external comparator is claimed. The new Faltings modules are disjoint and retained by merging into the updated main.

## Genuine remaining work

**None of this constructs \(P_{R(1)}\) on an arbitrary Riemann surface** or proves its Green positivity from the real Dirichlet integral. The identities are proved for the *actual finite Galerkin model*, conditional on its explicitly named exterior Green positivity.

Not closed:
1. the exterior geometric boundary problem and normal derivative trace with correct orientation;
2. preservation of the constant/zero mode for that surface, and the real Fourier \(L^2\) decomposition;
3. graph closure of the unbounded continuation and the domain/range proof of its inverse for infinite \(L^2(S^1)\);
4. trace-class product estimate with the resulting geometric \(E^{-1}\), spectral determinant perturbation, BFK gluing;
5. Quillen metric, GAGA, Mumford/Deligne normalization, arithmetic DRR.

We explicitly do not assert the finite operator is already the geometric Wentworth operator or that the two papers have been fully formalized.
