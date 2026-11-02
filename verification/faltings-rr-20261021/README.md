# Checked Faltings source publication

Publication anchor: `00fdd35e1dad6fd4e28211db59b11bedc565cfa5`.
Coverage anchor supplied by the publisher: `00fdd35e1dad6fd4e28211db59b11bedc565cfa5`.
Original base: `868295142f2171d99ca747acc42b32e15d655e9b`.

## Scope

This manifest records **338 exact complete source units** out of the fixed 338-unit recoverable inventory. A unit is a module name plus its full source SHA-256, not an independent theorem count. The seven identical sources already present on the branch are counted once. 0 recoverable units are not listed here; unpublished proof candidates and private filesystem paths are excluded.

The final Faltings Riemann–Roch theorem is **not proved by this publication**. Each listed unit has recorded whole-source Lean 4.28.0 exit-0 evidence with its imports. There has been no successful joint build of all snapshots or of the final RR endpoint. Same-name modules in different isolated snapshot directories must not be combined into one import search path.

## Audit boundaries

- 193 units have standard-only axiom reports for the **named own-source declarations listed individually** in the linked CHECK records. These reports permit only `propext`, `Classical.choice`, and `Quot.sound`; they do not audit every declaration in the file.
- 12 units have whole-source exit 0 and named reports for **imported declarations only**. Those reports are not an audit of the source's own endpoints.
- 133 units have whole-source exit 0 but **no dedicated named printed axiom audit**. Successful compilation is not represented as a transitive axiom certification.

The separate 131-source lexical/provenance review is supporting evidence only. It covers 128 theorem-containing sources and three definition-only sources. Its recorded provenance is 80 proved applications/application cuts, 48 unchanged accepted dependency prefixes, two definition-only applications, and one prefix with a recorded local repair. The queue label “donor” does not mean every source is an unchanged donor. That review found no flagged direct unsafe/custom-axiom/unfinished constructs, but it found no embedded rejecting axiom audit and does not establish anything about transitive imported axioms. The two recovered no-print sources are not silently added to that earlier 131-source review.

## Exact bytes and evidence

`MANIFEST-INDEX.json` is the compact public index. It binds each source to its module name, full SHA-256, repository-relative source location, full CHECK path and hash, and audit classification. The linked already-published CHECK records contain the complete-source result, compiler logs, named audits and available import provenance; these are not duplicated in the index. The expanded `MANIFEST.json` is optional and is not required to use the index. Original headers are preserved, including stale historical “source only” wording when a later unchanged-source check supplies exit-0 evidence. No proof body or header was edited to reconcile such wording. No compiled artifacts or secrets are included. Artifact hashes are provenance identifiers only, not distributed build artifacts or a portable joint-build environment.

Four provenance exceptions were recovered by fresh unchanged-source checks: canonical unit boundary, finite-place residue fields, vertical H1 coherent image, and original Čech naturality. The vertical H1 source `70643a23b8664713111b89cdcf9efa51d5241ba747d5591abdad39f8bf852beb` is included in the 338-unit inventory. One different historical complete base-change source, `2f12c7f5f409bfd83b9f1f12a7314e6d586ee374b414b0a31e886e2a3655de4a`, remains unrecoverable and is separately excluded; no substitute bytes or compiled artifact stand in for it.

## Remaining RR applications and remote validation

`RR_GAPS_CURRENT.md` and `RR_GAPS_CURRENT.json` give the fresh backward bisection against the source publication anchor. The common actual geometric binding and all three geometric increment arguments remain open. The actual signed decomposition is closed; normalized S6 trace, local adjunction, and the algebraic horizontal adjunction are reused, not reopened.

`TREE_VERIFICATION.json` records a non-truncated readback of the immutable source commit. All 338 source Git blobs and all 338 CHECK Git blobs match the published exact bytes and SHA-256 index, including the seven preexisting sources. This is publication-content verification, not a joint Lean build or a proof of the final RR theorem.
