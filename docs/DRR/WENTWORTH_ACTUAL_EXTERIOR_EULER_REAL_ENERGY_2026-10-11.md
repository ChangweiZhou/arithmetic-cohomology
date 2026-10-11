# Actual exterior Euler equation and real-part energy

These are further indispensable producers for the [paper critical path](WENTWORTH_PAPER_CRITICAL_PATH_2026-10-11.md): the actual exterior boundary problem used in [Wentworth 2008, Proposition 3.5](https://math.umd.edu/~raw/papers/bose.pdf), followed by Corollary 3.6, Proposition 5.1 and Theorem 1.3.

## Exterior weak equation

The previously constructed constrained minimizer fixes the original scalar-area L2 input on the physical coordinate disk. Its Euler identity is now tested against the original global chart lifts whose supports avoid that disk. The actual integrated differential pairing is converted to the literal chart cutoff pairing. On every original positive chart target physically away from the disk, the conjugated metric cutoff of the completed derivative satisfies the exact distributional dbar equation with its genuine cutoff error.

The existence theorem specializes this equation to a minimizer for every original globally smooth scalar datum, while retaining the fixed-disk a.e. equality and energy bound. No global adjoint-domain membership is assumed or claimed.

## Real-part energy contraction

For every original globally smooth complex scalar f, the actual completed differential satisfies

- norm(D(Re f)) squared = Re(inner(D(Re f), D(f)));
- norm(D(Re f)) ≤ norm(D(f));
- the literal integrated scalar energy satisfies E(Re f) ≤ E(f).

The first identity follows from the proved original global Green formula and real-part commutation of the actual scalar Laplacian. Cauchy–Schwarz gives contraction. The energy is the original partition-integrated squared dbar coefficient; there is no substituted abstract quadratic form. This is the real projection estimate needed for the later radial trace bound.

## Exact verified scope

Four new Lean files, with four successful focused checks and ten standard-only axiom reports. Exactly two required source-identical inputs are copied from the already published Faltings commit `e20e777df1ed7b621f1e1ac2bf989474201eba7b`: `ChartRealLaplacian` and `ComplexFibreSmoothScalarRealLaplacian`. The exact source union has 249 files, including 243 unchanged Wentworth dependencies. The receipt records all source hashes and source-matched logs. One compiler thread, 6500 MB, 180 seconds per source, and default heartbeat limits were used; no hosted CI was requested.

## Remaining gates

Local smooth regularity with its differential certificates, genuine smooth harmonic exterior realization, and radial trace approximation remain separate proof obligations. Density is required in the actual real-valued circle L2 space first, followed by complexification. The bounded continuation direction is E inverse, the restriction to the outer circle. This checkpoint does not establish full-L2 exterior solvability, Proposition 3.5, determinant asymptotics, or bosonization.
