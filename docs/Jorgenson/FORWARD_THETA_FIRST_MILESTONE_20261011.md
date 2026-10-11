# Jorgenson forward sweep: first theta milestone (2026-10-11)

Source: J. Jorgenson, *Degenerating hyperbolic Riemann surfaces and an evaluation of the constant in Deligne's arithmetic Riemann--Roch theorem*, May 30, 2019, pp. 5--12, particularly (1.2), Proposition 2.1, Proposition 2.2, Corollary 2.3, and Theorem 2.4.

## Branch contract and overlap audit

- The repo's pinned shared base is `main@bfffb76655dad92daef8c6facff1809e00f7b209`.
- The reverse agent uses `jorgenson/reverse-deligne-20261011`, but this **remote ref was still at that base** when checked. Its newer commits and fifth-iteration files exist only in the retrieved local patch `Jorgenson_iteration5_local.patch`; no remote fast-forward or Lean kernel check may be inferred.
- Reverse-agent ownership: Theorems 9.2, 3.13, 3.12, signed low/high-spectrum trace comparison, finite-part Mellin, scalar/spin cusp gluing. This forward agent owns the first concrete period/theta inputs to Jorgenson Theorem 2.4, independently of the reverse agent's source tree.
- Reused instead of redoing: `RequestProject/Archimedean/HeatTwoTermZetaDerivative.lean` on main already formalizes the compact spectral Mellin derivative at zero; nothing in this checkpoint reimplements it.

## First forward proof target, rather than another conditional theorem

**Nonseparating degeneration.** For a growing imaginary period block of the form

    Y = [[a, ad], [ad, ad²+k]],    a>0, k>0,

its quadratic exponent is

    Q(x,n) = a*x² + 2*a*d*x*n + (a*d²+k)*n²
           = a*(x+d*n)² + k*n².

Consequently, the REAL Gaussian has an exact Fourier--Jacobi splitting

    exp(-pi Q(x,n)) = exp(-pi a(x+d*n)²) exp(-pi k n²),

and is bounded by `exp(-pi k n²)` for `a>=0`.

This is a Schur-complement bound, not a bound using the raw lower-right entry. It is essential when off-diagonal periods stay nonzero. Seven uncompiled, `sorry`-free Lean theorem proofs in `RequestProject/Jorgenson/ForwardThetaGaussian.lean` encode the quadratic identity, normal lower bound, Gaussian factorization, Gaussian upper bound and finite Fourier--Jacobi sum splitting, together with the finite separating theta-sum and norm factorizations.

**Full nonseparating genus-one test (analytic, not yet Lean).** Write

    T=-log|tau|²,    t=T/(4*pi),    Omega = i*t.

Then `theta(0,i*t) = sum_{n in Z} exp(-pi*t*n²) = 1+r(T)`, with

    r(T) = 2 sum_{n>=1} exp(-T*n²/4),
    0 <= r(T) <= 2 exp(-T/4)/(1-exp(-T/4)).

The inequality follows term by term from `n² >= n` for natural `n>=1` and geometric summation. Definition (1.2) gives

    ||theta||²(0,i*t) = sqrt(t) (1+r(T))².

Therefore

    -log ||theta||²(0,i*t)
      = 0.5 log(4*pi/T) - 2 log(1+r(T)),

and the explicit error estimate is

    |-log ||theta||²(0,i*t) - 0.5 log(4*pi/T)|
      <= 4 exp(-T/4)/(1-exp(-T/4)).

This recovers the **single nonseparating node** coefficient in Theorem 2.4, including the `4*pi` factor (equivalently `log(2*pi/T)+log 2` in Corollary 2.3). It does not rely on quoted determinant-asymptotic theorems. The analytic calculation is elementary, but its infinite-series bound and log step have not yet been Lean formalized.

## Source-level correction required before using Theorem 2.4

Proposition 2.1 states that a **separating node** has block-diagonal finite period limit, `Omega_tau -> Omega_X1 direct_sum Omega_X2`; Proposition 2.2 instead has a diverging `log(tau)/(2*pi*i)` entry for a **nonseparating node**. They cannot yield identical theta-norm asymptotics.

At a separating degeneration with nonsingular limiting period matrix and nonzero theta constant (for example two even elliptic theta constants tending to `Omega=diag(i,i)`), Definition (1.2) gives a positive finite theta norm limit. Hence `-log ||theta||²` stays bounded. An unconditional `0.5 log(4*pi/(-log|tau|²))` term, which tends to negative infinity, **cannot** apply to this case. As written, Theorem 2.4 seems to sum a log-log term over all nodes. This needs restriction to nonseparating/vanishing-cycle nodes (and possibly separate treatment of special vanishing theta characteristics). This is a mathematical consistency audit, not a claim that the whole manuscript is wrong: the reverse route uses a single nonseparating degeneration.

The finite block factorization is available in Lean. A full separating-family continuity theorem would additionally require control of the theta characteristic and uniform convergence of the lattice sum as period matrices vary.

## Where the two directions should meet

Forward:

1. **DONE mathematically / Lean source drafted:** 2x2 Gaussian Schur completion and finite theta block factorization, supported by symbolic and numerical checks. **Lean compilation not available.**
2. **DONE mathematically / not in Lean:** genus-one nonseparating theta asymptotic and explicit exponentially decreasing remainder above.
3. **OPEN:** replace scalar transverse variable by `m in Z^g`, with `A>0`, `d=A^{-1}b`, and `k=t-b^T A^{-1}b`; prove uniform shifted-lattice Gaussian bound in `m`, uniformly in the pinching index `n`.
4. **OPEN:** actual theta Fourier--Jacobi series normal-mode estimate and dominated convergence under Fay's period-matrix remainder, with non-vanishing theta characteristic assumptions made explicit.
5. **OPEN geometric:** identify the actual `Omega_tau` of the plumbing family and the theta characteristic `S_tau^2 = K_tau`; prove the needed instance of Theorem 2.4, **nonseparating only**.
6. **Meeting interface:** deliver this verified theta/volume limit to the reverse agent's `J1.theta`, `J2.4`, and `J4.weightedFinitePart` inputs. The reverse agent continues signed high/low spectral analysis; do not implement those gates here.

## Verification record

- `scripts/jorgenson_forward_math_audit.py` checked exact symbolic square completion in SymPy.
- 500 randomized strictly positive-definite Gaussian tests and 100 independent finite separating theta-product tests passed.
- `mpmath` at 65 decimal digits tested the theta asymptotic at `T=20,40,80,160,320`, with error shrinking from roughly `2.68e-2` to `7.22e-35`; all checked the proven geometric-series error envelope.
- **Not performed:** Lean kernel compilation, axiom audit, proof of the uniform higher-genus lattice bound, period-map geometry or full Theorem 2.4. This environment has neither `lean`, `lake`, GitHub network access for cloning, nor permission/need to consume GitHub Actions minutes.