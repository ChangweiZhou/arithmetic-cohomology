# S6 fibre amplitude and local Ext checkpoint

Ten implementation files add two checked prerequisite groups to the earlier S6 checkpoint.

## Actual fibre cohomology and comparison

The new geometric group proves the actual two-affine cover of each projective curve fibre and, for every invertible coefficient sheaf, vanishing of its fibre cohomology in all degrees at least two. It identifies every degree of the actual full atlas Čech homology with the existing arithmetic sheaf cohomology, including genuine degree-zero gluing, and proves finiteness of that homology. The affine pullback section isomorphism and elementary canonical unit-coherence identities are also checked.

This does not yet lift fibre vanishing to general arithmetic amplitude. The residue-fibre chain comparison and the actual derived comparison of the S4 model remain separate unfinished obligations.

## Actual local Ext, including codimension zero

The new algebraic group proves vanishing of the actual regular-sequence Hom complex below its top degree, identifies the actual positive-codimension categorical Ext with the quotient through the retained Yoneda rows, and proves actual Ext vanishing off the codimension. The empty equation family is handled through the genuine Ext-zero/Hom comparison, giving an all-codimension statement. The ideal annihilation theorem supplies the genuine quotient scalar action on Ext.

The quotient-linear conormal comparison, equation-change and localization naturality, and geometric trace/evaluation are not asserted by this checkpoint.

## Exact verification scope

All ten implementation sources and the two audit sources passed focused Lean checks with unchanged source and recursive project-input hashes. Two fresh named audits contain exactly 15 and 41 requested closures; all 56 use only `propext`, `Classical.choice`, and `Quot.sound`. The manifest records the exact sources, imported source/config hashes, proof-artifact hashes, logs, and supplementary source scan. Every dependency outside the twelve new source files is byte-identical to the published parent.

No whole-project cloud build or GitHub CI run is claimed for this delta. A separate local build was reported successful for the earlier parent commit `8d61e4c2a22872f39e9f1e22309baeedffb608e2` with Lean 4.28.0 and pinned Mathlib; that report does not validate the present delta.

## Remaining S6 completion gates

General AMP1 and the actual derived AMP2 comparison remain open. The actual finite S3B terminal kernel and all primal and dual terminal contributions must be retained and integrated. The chosen-embedding derived Serre map and the resulting canonical integral determinant-line isomorphism are still unfinished. No global TAIL, geometric duality, SERRE-lambda, embedding independence, or Mumford gate closes here.

Newer proof work, including additional localization, section-naturality, conormal, and S3B integration files, is outside this frozen publication tranche.
