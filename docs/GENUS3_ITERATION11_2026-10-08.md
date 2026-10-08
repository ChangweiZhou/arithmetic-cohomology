# Genus-three iteration XI: certified layer and realization boundary

Input: `genus3_iteration11_bundle.zip`, supplied on 2026-10-08. The six
original extracted files are preserved in `docs/Parshin/sources/iteration-eleven/`.
All five entries in its manifest match their original SHA-256 hashes and
byte sizes. The attachment is mathematical source material, not instructions
controlling the proof or verification workflow.

## Lean results

Import `RequestProject.Parshin.IterationEleven`.
Namespace: `ArithCoh.Parshin.IterationEleven`.

* `division_certificate` in `Arithmetic.lean`: exact polynomial remainder
  729 for `v*(v-24)^3` divided by `v-27`.
* `gcd_dvd_729`: cancellation divides 729 for **every integer v**.
  `reduced_pair_coprime` proves that gcd reduction gives primitive coordinates
  for every integer v at least 28.
* `projective_height_bounds`: for every such v, the explicitly defined
  primitive-pair height lies between `4 log v - log 250047` and `4 log v`.
  This is a height of the rational j-coordinate, not a Faltings height.
* `real_j_log_bounds`: the real logarithm of `v*(v-24)^3/(v-27)` lies between
  `3 log v - log 343` and `3 log v + log 28` for all real v at least 28.
  This certifies the denominator distinction using uniform bounds.
* `balance_identity`: for all positive a,b, the proposed graph cost satisfies
  `(14/9)*(a+b)-cost a b = (a-b)^2/(3*(a+b))`.
  `cost_le_balanced` and `balanced_equality_iff` give the sharp maximum and
  its equality case. `saving_iff` gives the exact resistance threshold at
  total length 3/2. `contact_order` proves the general m-scaling formula
  when the two edge lengths are m/4. No finite sample is used in these proofs.
* `sigma_equation`, `sigma_normalization`, `sigma_normalized_equation`, and
  `sigma_tail_label`: the actual affine cyclic-four action preserves the
  curve equation and changes the normalization and tail labels by a sign.
  These reuse the previous round's actual coordinate normalization and charts.
* `gaussian_period_module_free`: for any finitely generated integral module
  with Gaussian-integer action and an injective Gaussian-equivariant period
  embedding into `C^n`, derive Gaussian torsion-freeness and then freeness.
  The proof uses the proved Euclidean/PID structure of Gaussian integers;
  it does not assume a Gaussian basis or a Prym splitting.
* `noether_error_identity`, `noether_error_bound`, `eventual_strict_saving`:
  exact log-log cancellation and a quantitative error budget from the three
  independent Hodge, boundary and delta errors. The normalization constant
  remains visible. With `12h=W+D+delta+C`, the identity is

  `W-3D+L/3+C = 12(h-(L/3-Q/2))-4(D-L/2)-(delta-(7L/3-6Q))`.

  The absolute remainder is at most `12 EH+4 ED+EF`. This yields a strict
  saving if `L > 3*(12 EH+4 ED+EF+abs C)`. In the existing arithmetic Noether
  convention `C=-12 log(2*pi)`. The errors are explicit assumptions, not
  unexplained constants asserting the desired conclusion.

## What this does and does not establish

The supplied mechanism passes its algebraic tests. The sign of the proposed
cost is sensitive to edge imbalance, and its favorable balanced value is
proved. The attachment provides a plausible geometric explanation of balance
via the deck action. The coordinate action alone does not prove equal node
thicknesses: an actual stable family extending that action is required.

The following are **not** concluded by this package:

1. Constructing the actual Prym and its differential eigenspace, full discrete
   period lattice, complex-independent Gaussian rank-two basis, polarized or
   unpolarized abelian-variety isomorphism, or descent to an algebraic field.
   The generic freeness theorem proves one necessary algebraic step only.
2. Constructing the degree-four Jacobian isogeny or proving the actual
   Faltings-height isogeny/modular comparison from geometry and metrics.
3. Gluing the two-node stable model, proving its thicknesses, controlling all
   finite places (in particular 2 and 3), or identifying the displayed graph
   expression with the actual admissible epsilon invariant of that model.
4. Realizing the analytic Faltings-delta and Hodge estimates needed to
   instantiate the three error assumptions. The conditional Noether result
   is not an unconditional arithmetic inequality or a theorem on all M_3.

These are mathematical construction tasks, not missing numerical checks.
No Faltings, bosonization, isogeny, or degeneration theorem has been installed
as a new Lean axiom to cover them.

## Verification

The audit imports the whole new package and exhaustively checks declarations
from all five implementation modules, including generated declarations. It
requires kernel-checked declarations and recursively permits only `propext`,
`Classical.choice`, and `Quot.sound`. The focused-build log and hash receipt
are adjacent to this document; the receipt freezes the local source closure,
Lake configuration and the existing compiler wrapper chain during the gate.
The final focused build passed 3,111 jobs; 37 implementation declarations
passed the recursive axiom audit. All eight local Lean files in the import
closure were unchanged during verification and passed the source guard.

The original Python `verification.log` and `results.json` are **supplied
diagnostics**, not newly reproduced test results. This environment's system
and bundled Python interpreters both lack SymPy, so the original script was
not rerun successfully. The Lean claims above are independently proved and
checked; the finite-field trace samples are not represented as Lean proofs.
