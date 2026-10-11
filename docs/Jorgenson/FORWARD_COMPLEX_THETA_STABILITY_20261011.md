# Jorgenson forward iteration 9 — concrete theta stability under period errors

Date: 2026-10-11. Intended base: `jorgenson/forward-deligne-20261011@eef3e4ea`.
Source: Jorgenson's 30 May 2019 manuscript, §2 (Proposition 2.2,
Corollary 2.3 and Theorem 2.4). This is a **forward** construction;
the reverse branch's spin, Mellin, Quillen and spectral analysis are untouched.

## Completed mathematical step

For a symmetric complex genus-two period matrix

    Ω = [[B,c],[c,w]],
    Im Ω = [[a, a*d], [a*d, a*d²+k]],     a>0, k>0,

set λ=a*k/(2*k+a*(1+2*d²))>0. The earlier forward lemma proves

    a*(m+d*n)²+k*n² >= λ*(m²+n²)  for all m,n in R.

Let E=[[E_B,E_c],[E_c,E_w]] be symmetric complex with

    max(|E_B|, |E_c|, |E_w|) <= δ,   0<=4δ<=λ.

For each lattice vector p=(m,n) in Z² write

    z_p = πi (m² B + 2mn c + n²w),
    u_p = πi (m² E_B + 2mn E_c + n²E_w),
    Q_p=m²+n².

The *actual* coefficient bounds are

    Re(z_p) <= -π λ Q_p,                 (1)
    |u_p|  <= πδ(|m|+|n|)² <= 2πδQ_p. (2)

The pinned Mathlib `Complex.norm_exp_sub_sum_le_norm_mul_exp` at `n=1`
implies the unrestricted (not small-u) inequality

    |exp(z+u)-exp(z)| <= exp(Re z) |u| exp(|u|).

Using (1), (2) and `2δ<=λ/2` gives the pointwise analytic gate

    |exp(z_p+u_p)-exp(z_p)|
       <= 2πδ Q_p exp(-π(λ/2)Q_p).       (3)

This is a *proved mathematical bound on the true complex theta
summands*, with no assumed holomorphic-variation theorem.

## Absolute convergence and theta-level bound

The integer Gaussian sums

    Σ_(j∈Z) exp(-πt j²),
    Σ_(j∈Z) j² exp(-πt j²)

are finite for every t>0. The pinned Mathlib already proves their
summability in `HurwitzKernelBounds.summable_f_int` at k=0 and k=2.
By its `Summable.mul_of_nonneg` and `Summable.tsum_prod` machinery,

    K(t) := Σ_(m,n∈Z) (m²+n²) exp(-πt(m²+n²))

is an actual finite positive real number, *constructed from a convergent
series*, not introduced as a structural field. Absolute summability
and termwise (3) yield

    |Theta_2(0,Ω+E)-Theta_2(0,Ω)| <= 2πδ K(λ/2). (4)

An elementary explicit upper envelope is available. For
q=exp(-πλ/2), note that j²>=|j| for all integers, hence

    Σ q^(j²) <= P(q):=(1+q)/(1-q),
    Σ j² q^(j²) <= V(q):=2q(1+q)/(1-q)^3.

Therefore

    K(λ/2) <= 2 V(q) P(q) = 4q(1+q)²/(1-q)^4,

and (4) gives the closed-form estimate

    |Theta_2(0,Ω+E)-Theta_2(0,Ω)|
       <= 8πδ q(1+q)²/(1-q)^4.         (5)

IMPORTANT: `K` is generally strictly LESS than its geometric-series
bound. The displayed rational expression is **not** an equality for
K. Its explicit evaluation remains a separate Lean corollary; the
new Lean majorant uses the actual convergent `K`.

## Lean progress (source-level, not compiled)

Three standalone modules are prepared:

- `RequestProject/Jorgenson/ForwardComplexExpStability.lean`:
  `complexExp_sub_one_global`, `complexExp_increment_lipschitz`,
  `complexExp_gaussian_margin`, all reusing actual Mathlib bounds.
- `RequestProject/Jorgenson/ForwardGaussianLatticeMoment.lean`:
  real Gaussian and second-moment summability, two-dimensional
  product summability, and `thetaLattice_stability_of_pointwise`.
- `RequestProject/Jorgenson/ForwardThetaPeriodLipschitz.lean`:
  genuine concrete quadratic-form, complex-norm, Schur coercivity,
  theta-summand comparison and `actualThetaPeriod_lipschitz`.

The final consumer identifies its summands with the existing
`pinchingTerm` from `ForwardOuterSeries.lean`, not an unrelated theta
symbol. It assumes ONLY the explicit, externally checkable entrywise
complex period error E and the already proved Schur coefficient
positivity. It does not assume theta convergence or theta stability.

At authoring time, `lean`, `lake`, and a Mathlib checkout are absent;
public GitHub DNS is also unavailable to the local terminal.
Thus these are **UNCOMPILED Lean drafts**, not kernel-certified
proofs. No GitHub Actions minutes are spent.

## Independent verification

`forward_theta_period_lipschitz_audit.py` ran 1,440 high-precision
checks with mpmath: actual complex exponent remainder (360),
coercivity (360), actual complex theta-term variation (360), finite
lattice moment versus its correct geometric upper envelope (120),
true complex theta series perturbation (120), and positive determinant
of the perturbed period (120). All passed. Delimiter/nested comment
checks passed for all new Lean modules. These numerical and static
checks are not Lean elaboration.

## Remaining critical path

1. Focused Lean 4.28.0 compilation + import/API repair for this chain.
   If the kernel rejects any drafted proof, it remains open.
2. Lean-proof the explicit geometric-series moment evaluation (5)
   from the already summable actual K.
3. Supply **genuine Fay plumbing** `Ω_tau-Ω_model=O(tau)` for the
   original Riemann surface family, rather than a model-only statement.
4. Transport the correct theta characteristic / spin structure and
   distinguish vanishing theta constants and separating nodes.
5. Join the reverse agent's `J2.4` interface; do NOT duplicate its
   spectral, spin cusp or Mellin estimates.
