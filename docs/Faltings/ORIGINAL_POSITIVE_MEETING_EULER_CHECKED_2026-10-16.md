# Checked positive cancellation and weighted Euler increment on the full fibre

Date: 2026-10-16. Parent: dec8f6f8f9baa598418fd7720557c6f7608789d1, existing codex/faltings-branch.

## Construction and exact map

Let K be a number field, C the existing projective flat relative curve, E its relative effective Cartier divisor, v an original base-scheme point, and L a genuine locally rank-one sheaf on the full scheme-theoretic fibre X_v. Write a : W = E_v → X_v for the actual meeting map and I_W for its actual immersion ideal.

The existing commonFrames construction for L and I_W defines a positive line P through its inverse-ideal object invGF. The checked result proves LocallyRankOne P and constructs an isomorphism from the literal adjunction-unit restriction kernel twistDown a P to L. The inverse of this cancellation followed by the actual insertion-sequence inclusion equals the common-frame inverse tensor comparison followed by native ideal multiplication. Thus the inclusion normalization is retained, not merely the isomorphism class.

These four declarations work at an arbitrary original base point. No extra frame, atlas, residue-flatness or reducedness premise is supplied by the caller.

## Native H0/H1 Euler transport

At a height-one prime v, the same cancellation induces cohomology equivalences linear for the unchanged native kappa(v) actions in both degrees zero and one. Applying those equivalences to the preceding full-fibre Euler formula proves

chi_kappa(v)(P) - chi_kappa(v)(L)
  = (sum over every z in W of the original surface local intersection length at z
       times the original surface residue-field degree at its image).toNat,

with the right side then cast to the integers. The sum is an extended-natural sum already proved finite in the preceding actual nonreduced meeting theorem; the conversion loses no information. Each chi is dim H0 minus dim H1. Both H1 terms remain. No ambient H1 vanishing, higher-vanishing input, Euler formula hypothesis, singleton support, reducedness or global-sections/one-stalk identification is used. The finiteness and original scalar actions come from the already checked full-fibre chain.

## Focused validation and preserved first failure

OriginalPositiveMeetingEulerCore.lean has SHA256 364022f10727101920012396695dfa91cf26cd44114407b0ccf62fb70b488d79. The producer's compiler passed at 22:34:17 UTC and the ordinary six-name audit passed at 22:34:39 UTC on 2026-10-16; the complete gate ended at 22:34:41 UTC. Root independently accepted it at 22:35:07 UTC. The audit covers the five new public declarations and the existing HR_linearEquiv_of_iso; all reports use only propext, Classical.choice and Quot.sound. Both setup/compiler pairs exited zero. Compiler stderr was empty; setup replayed eight pre-existing linter warnings retained in the receipt.

The first attempt failed while normalizing the native cohomology aliases at the final Euler rewrite. Its failed source, compiler log, terminal and partial setup are preserved. The repair adds only two explicitly typed change steps at h0 and h1. All public statements, assumptions, native actions, the final Euler rewrite and the default heartbeat are unchanged. The audit source is unchanged. The cumulative allocation origin and both attempts remain recorded; no usage was reset.

All 211 dependencies in the 213-source active closure are already byte-identical on the parent branch. This packet changes no dependency or compatibility facade. The exact audit output and compact receipt are in verification/faltings-native-positive-meeting-euler-20261016/.

## Precise remaining distinction

P is the checked chosen inverse construction for the actual full-fibre meeting ideal. This checkpoint does not identify it with the pullback of a globally specified positive Cartier-twist line on the original surface. A global native-ideal base-change isomorphism compatible with the actual inclusion, followed by inverse/pullback comparison, remains to be checked or reused.

The full-fibre meeting W remains distinct from an individual-component zero scheme. Individual-component/cycle comparison, global arithmetic RR and its metric comparisons remain separate. No whole-branch build or complete RR theorem is claimed.
