# Checked full-fibre Euler increment equals the complete weighted intersection sum

Date: 2026-10-16. Parent: `d16db840f7690929c9c7aa418ce6364947e964b3`, existing `codex/faltings-branch`.

## New checked same-scheme Euler identity

For a number field `K`, the existing `ProjectiveFlatRelativeCurve C`, a relative effective Cartier divisor `E` of `C.f`, an arithmetic height-one prime `v`, and a genuine locally rank-one module sheaf `L` on the full scheme-theoretic vertical fibre `X_v`, let `W = E_v` be the existing horizontal meeting scheme and let `a : W → X_v` be its actual map. Put `k = κ(v)` and `K_L = ker(L → a_*a^*L)`, the kernel of the actual restriction unit. The theorem `ArithCoh.Faltings.Calculus.originalVerticalFibre_horizontalInsertion_euler_eq_weightedIntersection` proves

`χ_k(L) − χ_k(K_L) = (toNat (Σ z∈W, original surface local intersection length at z * [κ(x_z) : κ(C.f x_z)])) : ℤ`.

Each Euler number is the actual integer `dim_k H0 − dim_k H1`; both H1 terms remain. The sum is formed in extended natural numbers and includes all points and nonreduced local multiplicities. The preceding coordinate-dimension theorem identifies it with a finite natural finrank, so `toNat` loses no multiplicity and does not truncate an infinite sum to zero.

## Why the geometric and scalar data now match

The existing map `a : E_v → X_v` is proved to be a closed immersion. If `p : X_v → Spec k` and `π : E_v → Spec k` are the actual structure maps, the proof establishes `a ≫ p = π`. This equality aligns the coordinate-algebra scalar action used by quotient H0 with the action in the checked global weighted sum, including the dependent module instance.

Properness of the full vertical fibre gives compactness, and the existing local-frame and finite-atlas constructions derive a finite affine line-bundle atlas from `LocallyRankOne L`. It is not an extra input. The checked full-fibre cohomology-finiteness theorem then supplies the required H0/H1 finiteness. The restriction unit is epimorphic; its canonical kernel exact row proves kernel H0/H1 finiteness and the six-term Euler identity without assuming the kernel is a line bundle.

Only the supported quotient's H1 vanishes, because its finite support is affine and the restricted line is quasicoherent. Its actual H0 is identified with the independent coordinate algebra `Γ(W,O_W)`. Substituting the checked nonreduced global weighted sum gives the displayed identity. No H1 or H2 vanishing on the full fibre is assumed or proved here.

## Validation and retained repair

The final producer passed at 19:14:03 UTC and the exact four-name audit at 19:14:23 UTC on 2026-10-16; the gate completed at 19:14:24 UTC. Both compiler exits are zero and compiler stderr is empty. Setup stderr retains replayed linter warnings from existing dependencies; their exact locations and evidence hashes are recorded in the receipt. All four axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. All fourteen accepted producer artifact hashes were rechecked; compiled artifacts are excluded from publication.

The initial attempt could not rewrite the hidden target module instance of the quotient-H0 equivalence. The minimal repair explicitly forms its dependent type and transports it by `Eq.mp` along the already proved actual equality `a ≫ p = π`. Native scalar actions, hypotheses, imports and heartbeat settings are unchanged. The failed source, execution and exact repair diff remain pinned; only the final checked source is published.

The active project closure has 182 sources: this producer and audit, plus 180 accepted dependencies whose source bytes match the parent. All 190 retained sources in the larger immutable gate binding also match the parent. No donor or compatibility facade is added. See the [compact checked receipt](../../verification/faltings-full-fibre-euler-weighted-20261016/CHECKED_RECEIPT.json) and [exact audit output](../../verification/faltings-full-fibre-euler-weighted-20261016/OriginalVerticalFibreEulerWeightedAudit.log).

## Scope of the closed join and remaining gaps

The Euler/global weighted-sum join is now closed on the full vertical fibre with the very same `W = E_v`. This was achieved by proving the Euler statement on that full fibre, without identifying `W` with a finite zero scheme on an individual irreducible component. A component-specific cycle/intersection formula still needs its own actual zero scheme and geometric comparison.

The actual restriction kernel still needs identification with the desired Cartier/invertible twist. Component curve-RR and adjunction hypotheses in the arithmetic normalization bridge are not discharged by this full-fibre horizontal insertion result. Principal-divisor and global arithmetic RR assembly, intrinsic constant-field extension degrees, higher-cohomology vanishing, and actual determinant/analytic metric constructions remain open. The blocked vanishing route and earlier uncompiled compatibility facade are unchanged. No full arithmetic RR, whole-branch build or CI pass is claimed.
