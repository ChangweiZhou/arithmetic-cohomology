# Iteration XXV: integral packets and signed finite-graph tests

## Result and limits

The two attached `RESEARCH_HANDOFF (1).md` / `(2).md` files are identical XXIV handoffs. Their graph-Hodge packet algebra was already formalized at `1b556ae`; this round reuses those producers and adds seven XXV modules. Attached documents are research inputs, not repository instructions.

The main new unconditional Lean results are actual integer matrix cokernel cardinalities, a fixed-charge electrical jump identity and its exact equality criterion, and epsilon superadditivity for a two-edge banana graph with genus-one vertices. A K4 one-edge slice supplies an independently solved Poisson certificate and exact epsilon/curvature calculation. The analytic arc transport is explicitly conditional on a uniformly bounded graph remainder.

**The universal epsilon superadditivity conjecture is still open here.** No theorem identifies these finite-graph calculations with an actual Neron model, Faltings delta, Lear extension, Quillen metric, or global number-field inequality. The target remains the original arithmetic problem, with its archimedean and base-field terms; `W < 3 D_node` is not substituted.

## Lean producers

All names below are in `ArithCoh.Parshin.IterationTwentyFive`.

- `IntegralMonodromy.lean`: constructs `integralCokernel A` as the actual quotient of integer coordinate vectors by the range of `Matrix.toLin' A`. `integer_matrix_injective` proves injectivity from nonzero determinant by the adjugate identity. `integralCokernel_card` uses mathlib's proved integer quotient/Smith-normal-form theorem to obtain `Nat.card = det.natAbs`. `integerCycleGram_det_packet`, `integerCycleGram_det_positive`, and `integerCycleGram_card_packet` connect all five existing rank-three cycle matrices, for arbitrary positive integer lengths, to their actual packet polynomial. `componentGroup_card_of_equiv` requires an independently supplied geometric equivalence, not a stipulated group order.
- `CurrentJump.lean`: `current_jump_identity` derives the two weighted square energies from three actual Poisson solutions with the same charge. `current_jump_nonneg` and `current_jump_zero_iff_original` prove nonnegativity and equality precisely when the two original optimal currents agree. The supplied potentials solve Poisson equations; no assumed minimum-energy conclusion occurs in the hypotheses. This is fixed-charge energy, not canonical epsilon.
- `EdgeIntegral.lean`: `edgeSlope_integral` evaluates the actual real interval integral of the square slope to `d^2/l + l*q^2/3`. It uses integrability and interval integration producers, not quadrature samples.
- `Banana.lean`: the two-edge Poisson solution gives resistance `ab/(a+b)`. The actual edge-integral tau is `(a+b)/12`; canonical vertex weights are two at each endpoint, so the finite-graph theta is `8ab/(a+b)`. With the explicitly defined graph epsilon `(8/3)tau + theta/6`, `banana_epsilon_jump` proves

  ```text
  epsilon(a+c,b+d) - epsilon(a,b) - epsilon(c,d)
    = (4/3) (ad-bc)^2 / ((a+b)(c+d)(a+b+c+d)).
  ```

  All four lengths are arbitrary positive reals. Equality is exactly `ad=bc`; proportional scaling has zero jump. The graph invariant is defined and computed here; its curve-level canonical interpretation is not constructed.
- `K4Slice.lean`: one edge has length `t>0`, the other five have length one. `k4_poisson` verifies the grounded Green matrix for every ordered vertex pair. Resistance equals the actual solved energy. `k4_tau_integral` identifies the edge expression with actual real integrals. The graph epsilon is `(2t^2+18t+13)/(9(t+1))`, giving `11/6` at unit lengths. A rational extension agreeing on the positive slice has first derivative `2/9 + 1/(3(t+1)^2)` and strictly negative second derivative `-2/(3(t+1)^3)`. This is a one-dimensional slice, not six-variable concavity or a proof on all graph cones.
- `UniformArc.lean`: packet values are at least one for lengths at least one. `uniform_delta_arc` and `uniform_perturbed_delta_arc` retain the explicit `-6 log P(n)` counterterm and transport a **single** uniform analytic bound over all directions. Direction-dependent bounded remainders are insufficient to instantiate these hypotheses. No bounded-remainder hypothesis is discharged by quoting an external paper.
- `PacketSize.lean`: proves the generic bound `P(l) <= #bases * (sum l)^r` and the actual limit `log P(kn)/k -> 0` along each positive ray. The sharper universal factorial bound `r! P <= D^r` is not claimed by these Lean modules.

The existing five packets have not been promoted to a Lean classification of all 41 singular stable graphs. Their full-rank integral cycle bases are proved in XXIV, but general subdivision, graph contraction compatibility, and Raynaud identification remain distinct work.

## Verification

The entrypoint is `RequestProject/Parshin/IterationTwentyFive.lean`; `IterationTwentyFive/Audit.lean` exhaustively selects producer declarations by their originating module, verifies kernel-check markers, and recursively checks axioms. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. No `sorry`, extra axiom, or `native_decide` is used.

`scripts/check_genus3_iteration25.py` freezes the RequestProject import closure, source archives, build configuration, compiler and shared wrapper/runtime hashes before the focused build, then requires them unchanged. The final gate passed: **7 producer modules, 111 audited declarations, 18 local source-closure files, and 3,150 focused build jobs**. The recursive axiom set is exactly the three standard axioms, the source scan found no forbidden declarations, and all frozen inputs were unchanged. The final focused-build log and JSON receipt accompany this report. Existing shared build capacity/runtime settings were left unchanged. This is a focused build, not a repository-wide build.

Supplementary exact Python reruns are archived separately in `GENUS3_ITERATION25_2026-10-08.supplementary.json`. They reproduce the XXIV attached script, the XXV integral/subdivision/Smith tests and 123 fixed-charge cases, and the exploratory 328 epsilon pairs (176 positive, 152 zero, none negative). Those tests do not establish universal epsilon superadditivity. Original supplied scripts and receipts remain byte-preserved under `docs/Parshin/sources/iteration-twenty-five/`, checked against `SHA256.json`.

## Remaining realization work

The integral-to-geometric equivalence must still be constructed from actual split stable-node models and Neron component groups. The uniform analytic comparison must still be produced from actual multi-node period/Faltings data. The five maximal cones require a genuinely universal canonical epsilon proof or counterexample, together with contraction compatibility. A signed graph term cannot alone control the remaining global arithmetic determinant costs. This round supplies no general Parshin, BMY, ABC, or conductor-only bound.
