# Checked Euler increment for actual finite closed support on the original component

Date: 2026-10-16. Parent: `81727edbe58a5585d0ca0b38508d7086a3f50784`, existing `codex/faltings-branch`.

## New checked identity

For the literal original vertical component `D` over the arithmetic base residue field `k = κ(v)`, let `a : Z → D` be a closed immersion whose composite to `Spec k` is finite, and let `L` be a genuine locally rank-one module sheaf on `D`. The new theorem `originalVerticalComponent_finiteZeroInsertion_euler_eq_coordinateDegree` proves

`χ_k(L) − χ_k(ker(L → a_* a^* L)) = dim_k Γ(Z, O_Z)`,

where each `χ_k` is the actual integer `dim_k H0 − dim_k H1`, and the map is the actual pullback-pushforward restriction unit. Both H1 terms on the component are retained. The right-hand side is the independently defined coordinate-algebra dimension of the actual finite scheme; it is not defined as an Euler difference.

The other inputs are a number field `K`, `ProjectiveFlatRelativeCurve K`, the original height-one point `x`, the height-one arithmetic prime `v`, and its actual vertical equation `hx`. No component H1/H2-vanishing assumption, finite generic-function-field premise, or line-structure assumption on the restriction kernel is introduced.

## Why the identity is geometric

The restriction unit is proved epimorphic, giving its canonical kernel short exact sequence and the native `κ(v)`-linear cohomology maps. The kernel's H0 and H1 finiteness follow from this exact row and the previously checked component finiteness theorem; they are not assumed via a kernel-line premise.

Only the supported quotient's H1 vanishes. Its actual support is finite and affine, and the restricted line sheaf is proved quasicoherent through local frames and a finite affine atlas. Closed-immersion transport and the checked finite-scheme line-section comparison identify its H0 with `Γ(Z,O_Z)`. The six-term rank-nullity identity then gives the stated integer equality.

`OriginalFiniteFieldSixTermEuler` retains every non-import byte of the existing remote source; its two explicit tactic imports are the only source change. `OriginalComponentFiniteZeroEulerCore` contains the new geometric application. Two missing previously checked D owners, `SheafLinearH0ExactCore` and `SheafLinearLESCore`, supply the required linear exactness/connecting maps. No other donor or facade is changed.

## Validation and provenance

The rank producer passed at 17:39:39 UTC, the final receiver at 17:58:11 UTC, and the exact eight-name audit at 18:00:46 UTC on 2026-10-16. All compiler exits are zero and compiler stderr is empty. The eight axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. Four accepted families (two producers and two donors) retain their exact receipts and all 56 artifact hashes have been rechecked; compiled artifacts are not published.

The active audit's project import closure has 168 sources: 163 already match the parent byte-for-byte, and the five changed/new Lean files are exactly those named above plus the audit. The immutable gate binding also pins one retained earlier audit as evidence, giving 169 bound sources; that earlier audit is unchanged and is not part of the new audit's import closure.

See the [compact checked receipt](../../verification/faltings-original-component-euler-20261016/CHECKED_RECEIPT.json) and [exact audit output](../../verification/faltings-original-component-euler-20261016/OriginalComponentFiniteZeroEulerAudit.log). The receipt preserves the failed identifier/type-alias attempt, reduction-bound failure and three-helper refactoring, integer zero-cast repair, and final audit-header repair. Historical source-only prose in the unchanged rank module is superseded by the accepted execution recorded here, without changing that source's proof bytes.

## Remaining gaps

This closes the actual finite-support restriction-kernel Euler increment. Identifying that kernel with the desired Cartier/inverse-ideal tensor line remains a separate join. The independent coordinate-algebra dimension still needs its local residue-degree/length/cycle/intersection comparison, followed by the intended principal-divisor and global insertion/RR assembly. No component/global finite-field RR, adjunction, arithmetic degree or metric-existence conclusion follows from this identity alone.

The arithmetic base field κ(v), intrinsic constants `Γ(D,O_D)`, and generic-point function field κ(x) remain distinct roles; no intrinsic constant-field degree-one normalization is imposed. Higher component vanishing, the blocked Mayer–Vietoris route, actual determinant/analytic metric constructions and full arithmetic RR remain open. The prior uncompiled compatibility facade is unchanged. No whole-branch build or CI pass is claimed.
