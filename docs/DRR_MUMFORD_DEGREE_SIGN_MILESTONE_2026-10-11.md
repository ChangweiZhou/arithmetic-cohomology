# DRR Mumford/Deligne: fixed-section arithmetic-degree milestone (2026-10-11)

**Branch:** codex/drr-branch. **Status:** Lean source candidate; NO local Lean compiler was available in this environment. The full canonical global Mumford/Deligne comparison remains OPEN.

## Critical path from the current repository

1. CP1: construct the canonical generic Mumford comparison section from the actual cohomology determinant and norm-defined Deligne self-pairing, with model/cover independence and Koszul signs. The existing actual Serre map lambda(O) → lambda(omega) does NOT give this Mumford section.
2. CP2: compute the finite local orders of that SAME section, showing ord_v(mu_K)=delta_v, with thickness/residue-degree gluing and the genuine lci discriminant.
3. CP3: instantiate the already-existing CriticalPathLocalGlobal corrected integral lattice descent using CP1 and CP2, identify the original geometric lines, and extend to all L using canonical variation/coherence.
4. CP4: identify true GAGA/Quillen determinant norms with the Faltings/Deligne norms and prove the Bott–Chern and normalization constants. The modeled M5MetrizedLine algebra is not the geometric comparison.

## Mathematical defect in the old arithmetic-degree hypothesis

ArithmeticDRRIsometry_Lemma5.IsometryDegreeBridge assumes deg(L1)=deg(L2)+m5NormDefect(L1,L2,mu) for EVERY nonzero complex scalar mu. This is impossible: with L1=L2 and unit generator norms, mu=1 gives defect 0, while mu=2 gives defect -log(2). A fixed degree cannot depend on mu. This assumption is not a valid route to Noether or DRR.

To avoid breaking existing consumers, the old file was not modified. The new MumfordDegreeComparison source works with ONE fixed nonzero generic section, transported through the actual comparison; the scalar is absorbed into the target section's norm.

## Correct finite and metric degree identity

Let o_i,v denote the two local orders for a fixed generic section and n_i,sigma its two archimedean norms. With prescribed finite weights log(Nv) and the explicit archimedean multiplicity convention:

    D_i = sum_v o_i,v * log(Nv) - sum_sigma log(n_i,sigma).
    d_sigma = -log(n_2,sigma / n_1,sigma) = m5NormDefect(arch1,arch2,1).
    D_1 - D_2 = sum_v (o_1,v-o_2,v)*log(Nv) - sum_sigma d_sigma.

If the genuine geometric Mumford comparison satisfies o_lambda12,v - o_pair,v = delta_v, then

    12 * deg_ar(lambda_bar) = deg_ar(DelignePair_bar(omega,omega))
                               + sum_v delta_v*log(Nv) - sum_sigma d_sigma.

Here the equality between degree of lambda^12 and 12 times degree of lambda uses the usual tensor-power norm convention. If the ORIGINAL geometrically normalized comparison is truly an isometry, d_sigma=0; if there is a Deligne/Wentworth/Faltings constant, its actual signed value must instead be substituted. The 4 log(2pi) shift and real/complex embedding weights must be established on the true analytic lines, not assigned by an arbitrary metric rescaling.

Sign regression: with no finite order, n1=1 and n2=2, D1=0, D2=-log(2), d=-log(2). Therefore D1=D2-d is correct, while the legacy D1=D2+d is false.

## Files and verification

- RequestProject/DRR/MumfordDegreeComparison.lean: fixed-section arithmetic degree; exact difference; Mumford finite-discriminant formula under an explicit local-order input; normalized isometry specialization under an explicit geometric norm input.
- RequestProject/DRR/MumfordDegreeComparisonAudit.lean: transitive axiom-print commands, NOT YET RUN.
- This document: the CP1–CP4 obstruction and sign ledger.

1,000 random numerical tests of the finite and archimedean formula passed. Lean/lake were absent in the local environment. None of the new Lean statements is represented as kernel-checked; no CI receipt is asserted. Global Mumford section, the local orders, universal metric normalization and canonical arithmetic DRR are still unproved.

Next actual proof obligation is CP1's canonical generic section followed by CP2's divisor orders; do not replace them with a free MumfordIso or hOrders data structure.
