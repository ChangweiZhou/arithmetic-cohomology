# External comparator plan and trust boundary

The requested external proof checker is the official
[leanprover/comparator](https://github.com/leanprover/comparator). It compares a
solution against separately frozen challenge statements, checks the transitive
axiom allowance and replays the exported proof into the kernel. It is distinct
from the internal source scan, compilation and listed axiom receipts.

## Public FLT reference audit

Reviewed `ImperialCollegeLondon/FLT` at commit
`eb6df2b018f81920cd48dd510417f0b7790c305e`:

- `.github/workflows/blueprint.yml` runs build, tests and lint
- `scripts/pre-push.sh` also runs `lake exe checkdecls blueprint/lean_decls`
- The pinned `PatrickMassot/checkdecls` implementation tests whether declaration
  names are present in the imported environment. It does not compare theorem
  statements or prove the absence of additional axioms
- `FermatsLastTheorem.lean` explicitly records `sorryAx` and `knownin1980s` in its
  current headline dependency set. That project's current intermediate status
  is not our end-to-end acceptance criterion

These are facts about the inspected revision, not a claim about every public
FLT-related project or future revision.

## Pinned compatible tool sources

For the unchanged Lean 4.28.0 proof project:

- Comparator tag `v4.28.0`, commit
  `7a0cae3df7a0200ff330c82420b8d88a51c9cac7`
- Its locked `lean4export` commit
  `048394e1afeeb52b0fa27bcf3f1ade2ff0f0ab6d`
- Its locked `Lean4Checker` commit
  `b7398199245524275543dec6113229c9bb4902e5`

Sources have been obtained; the comparator has **not yet been built or run**.
An actual compatible exporter and real sandbox are required. No fake Landrun
shim or silent removal of sandboxing is an acceptable substitute.

## Runner security constraint

The current official comparator README describes an additional AF_UNIX
restriction for Linux kernels before 7.1, because of a Landrun limitation. The
current cloud runner uses kernel 6.18.44, and the documented user-systemd launch
fails with an unavailable/denied user bus. This must be resolved with a supported
hardened runner before claiming the documented high-assurance sandbox guarantee.
The ordinary compiler build is unaffected. No comparator pass is currently claimed.

## Challenge rules

- Freeze the requested statement and all relevant definitions before checking
  the candidate; do not mechanically weaken the challenge to fit a proof
- Permit only `propext`, `Quot.sound`, `Classical.choice`
- Retain actual derived sheaf cohomology and the canonical base-ring action
- Reject a solution with a changed statement and one using `sorryAx` as negative
  controls before trusting the checker invocation
- Record exact sources/tool revisions, challenge hashes, command and exit code
- Keep small verified slices separate from the eventual unconditional
  projective-curve finiteness endpoint and the full Stage I–III goals

A trusted challenge file may contain the comparator's specified placeholder
proof; it belongs to the specification harness, never to the accepted solution
or project proof library. A result is end-to-end only when the accepted solution
proves the final geometric statement with no extra mathematical assumptions.
