# Parshin Experiment XLII — certified finite-place handoff

## Pin / scope

This is an executed, **read-only** independent experiment. No GitHub
repository, branch, or Lean checkout was modified. The source family is

- `F_s(t) = X*Y*Z*(X+Y+Z) + t*(X^4+Y^4+2*Z^4)`;
- `F_a(t) = X*Y*Z*(X+Y+Z) + t*(X^4+2*Y^4+3*Z^4)`.

Run `python verify_experiment.py` and `python check_receipt.py`.
These passes certify all displayed exact polynomial identities, factorizations,
recursive Pratt/Pocklington primality witnesses, local singular coordinates,
Hessians, quadratic-residue splitting and odd-place field-budget equality.
They are NOT Lean theorems and do NOT certify the full original Parshin deficit.

## Main finite-place theorem to formalize

The curve `C_13 = F_s(13)=0` has the following odd stable bad places:

| q | geometric singularities | residue splitting | thickness |
|---:|---|---|---:|
| 13 | six ordinary nodes | split over F_13 | 1 each |
| 3011 | one ordinary node | split | 1 |
| 63097 | one ordinary node | split | 1 |
| 433 | two ordinary nodes | exchanged over F_433^2 | 1 each |
| 988130667533 | two ordinary nodes | exchanged over F_q^2 | 1 each |

All other odd reductions are good for the given integral quartic.
All four large primes have recursive Pocklington certificates in
`exact_receipt.json`; the independent checker confirms them.
The characteristic 2 stable reduction remains unproved.

The rationality requirement is satisfied at odd places over
`K0=Q(sqrt(5))`, with discriminant 5. For
`K1=Q(sqrt(5),sqrt(13))`, discriminant 4225, and for the exact
odd-prime normalized reduced-node budget N_odd, prove:

    (3*N_odd + 4*d)(C13/K0) - (3*N_odd + 4*d)(C13/K1)
      = 7*log(13).

This uses explicit field discriminants, inertia degree data and the
transversality of local nodes. Do not define N_odd to be its numerical value.

## The key singularity mechanism

Under `u=x+y`, `v=x-y`, `w=v^2`, `z=1`, the involution x<->y
reduces the singular equations to a fixed quartic `S_t(u)` with
`Disc_u(S)=2048*t*H5(t)` and a moving quartic `R_t(u)` with
`Disc_u(R)=-1024*t^4*H8(t)`. The full ternary resultant is
`2^16*t^6*H5(t)*H8(t)^2`. The square H8^2 counts two separate
involution-exchanged nodes, NOT one node of thickness two.

Contrast the asymmetric `F_a(11)` at prime 7: the point `[6:2:1]` is
an ordinary node with Hessian determinant 3 (mod 7), and the smoothing
thickness is exactly 2. Thus exponent 2 of the resultant CAN record an
actual thickness 2, but need not do so.

Contrast symmetric `F_s(7)` at prime 17:

    R_7(u) = -(u-3)*(u+5)^3  (mod 17),  w_star(-5)=7.

Since 7 is nonsquare in F_17, the fibre has two conjugate A2 cusps.
The raw resultant exponent is 4, but this does NOT yield a reduced-node
count before an actual stable model. Mark local stable reduction UNRESOLVED.

## Systematic screen

- Exact higher critical discriminants show exceptional characteristics
  `{7,17,37,97,487,2789,16433}`.
- Fifty primes `7 <= p < 250` were evaluated. Thirteen have collisions;
  see `exception_contacts.csv`.
- Six quartics sourced from `swewers/quartic_reduction_data` were independently
  checked by exact ternary gradient resultants; no external reduction labels
  are trusted as proofs. See `random_quartic_diagnostics.csv`.

## End-to-end acceptance gate (not yet satisfied)

1. Construct the **actual** dyadic stable model of `C_13` over a specified
   global semistable field, preserving the exact field discriminant.
2. Connect the actual relative dualizing sheaf/Hodge line with its integral
   determinant lattice; no real-valued `hNoether` premise without a producer.
3. Certify the archimedean Faltings delta by analytic theorems or rigorous
   interval arithmetic and prove the exact normalization of numerical Noether.
4. Only then calculate a complete interval for the genuine Parshin (10)
   defect over the same global field.

Until this gate passes, the result is an end-to-end **finite-place**
certificate, not an end-to-end Parshin certificate.
