# Iteration 2: freshly checked projective twists

This draft contains the checked projective-twist implementation of
`iteration-2-pn-twist`, stacked on `iteration-1-projective-geometry`.
No earlier draft PR was merged or rewritten.

## Fresh verification completed October 2, 2026

At 00:36:29 UTC, all 33 modules in the PN-twist source/import closure had
successful post-recovery Lean 4.28.0 checks. The final dedicated endpoint audit
returned all 181 requested declaration receipts using only `propext`,
`Classical.choice`, and `Quot.sound`, with no missing or unexpected receipts.
All final source and compiled artifact hashes were revalidated afterward.

The actual N=1 sheaf comparison, principal polynomial/Laurent localization
transport and degrees 0, -1, -2, 1, 2, -4 are now checked. The coordinate,
product, triple/intersection restriction endpoints and O(0) are included in
the audit. See `verification/iteration-2-fresh/CHECKPOINT_007.json` for exact
source/import/artifact hashes, timestamps, and embedded compiler logs.

These are scoped PN-twist checks. They do not certify the separate Aristotle
integration additions, a full original arithmetic-project build, or the
external comparator. The new canonical integration is tracked separately in PR4.

## Mathematical work compiled before the interruption

- Actual integer-degree submodules inside homogeneous localization, including negative degrees
- Actual coordinate-unit frames, functorial localization maps, and their compatibility
- The genuine formula `e_j = (X_j/X_i)^n e_i` and integer-power triple cocycles
- `PNTwist R N n` as an actual module sheaf on the existing Mathlib Proj
- Actual rank-one coordinate trivializations and `PNTwist_zero_iso`
- The module-linear `PNTwist_sections` equivalence with the genuine degree-n localization
- Restrictions from both charts to one common pairwise localization
- Product-to-product naturality for arbitrary sections, common triple-intersection frames,
  and pair-to-triple compatibility
- A generic finite-chart-to-two-chart sheaf comparison, and the now-checked P1 endpoint

The scalar action on sections is induced by Mathlib's actual `Proj.awayToSection`
map. No local-section formula or cohomology finiteness is assumed as an input field.
The coordinate-open result is the principal scope; no unrestricted arbitrary-f
section theorem is asserted.

## Recovery and verification status

The executor became unavailable on 2026-10-01 around 21:16–21:18 UTC. When access
returned, the project directories were absent. The cause has not been established.
The sources here were recovered from complete recorded tool-output snapshots and
recorded edits, rather than reconstructed mathematical guesses.

All 14 published proof files were read back from GitHub and compared exactly with
the recovered bytes. Ten also match source SHA256 values preserved in successful
pre-interruption compiler receipts. Four were recovered from complete snapshots,
but their original receipt hash values were not retained: `LocalizedDegree`,
`CoordinateFrame`, `LocalizationRestriction`, and `IntersectionFrame`.

These four had successful compilation recorded before the interruption; their
recovered hashes are newly computed snapshot hashes, not independently recovered
historical hash values. This paragraph records the initial recovery evidence;
the later fresh checks above supersede its former rebuild-pending status.

A fresh forbidden-token source scan passed on all 14 recovered Lean files.
The retained 18-declaration local-algebra axiom output uses only `propext`,
`Classical.choice`, and `Quot.sound`. That is a scoped historical observation,
not the unfinished full endpoint audit. The complete original receipt directory
was lost; the recovery record explicitly distinguishes retained observations
from newly executed checks.

See `verification/iteration-2-recovery/RECOVERY_STATUS.json`, `SHA256SUMS`,
`SOURCE_SCAN.json`, and `LOCAL_ALGEBRA_AXIOMS_RECORDED.txt`.

## Beyond this checked scope

Canonical integration of the independent Aristotle affine/P1 contributions is
still being compiled and audited. S3A and S3B start only after that integration
passes its own gates. General projective-space cohomology belongs to Aristotle.

No cohomology, Serre vanishing, finite twist presentation, projective-curve
finiteness, C7, or external-comparator completion is claimed.

The subsequent proof chain remains actual `O(n)` → actual all-degree projective-space
cohomology with a Čech/derived comparison → finite twist presentations → C7.
