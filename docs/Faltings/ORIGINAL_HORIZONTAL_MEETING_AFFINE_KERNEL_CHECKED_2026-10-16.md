# Checked native affine kernel comparison for the horizontal meeting

Date: 2026-10-16. Parent: 4a6373b8b94ce78a00a1a159d8379a9ad69d78ae, existing codex/faltings-branch.

## Actual chart kernel and inclusion

Let K be a number field, C the existing ProjectiveFlatRelativeCurve, E a relative effective Cartier divisor of C.f, v any point of Spec(O_K), and U any affine open of the original surface X. Write j : X_v → X for the actual full-fibre map, m : W = E_v → X_v for the existing horizontal meeting map, S = Γ(X,U), and B = Γ(X_v,j⁻¹U). The B-action and S-algebra structure are the native ones induced by these section maps.

The checked definition ArithCoh.Faltings.Calculus.originalHorizontalVerticalMeeting_affineKernelTensorEquiv constructs a B-linear equivalence

ker(m.app(j⁻¹U)) ≃ B ⊗_S ker(E.ι.app U).

The checked theorem originalHorizontalVerticalMeeting_affineKernelTensorEquiv_symm_tmul proves the actual inclusion formula: after taking the inverse equivalence and including the kernel into B, the pure tensor b ⊗ i maps to b * j.app(U)(i). This compares the actual kernel submodule, rather than just an abstract module with the same size.

## Why the tensor comparison applies

The proof converts the already checked literal Cartesian square into pushout squares of affine section rings. It constructs tensor coordinates preserving both original ring maps, applies the flat-quotient kernel theorem, and transports the resulting equivalence back with the original multiplication action on B.

Crucially, the needed flatness is that of T = Γ(E.D,E.ι⁻¹U) over the arithmetic base ring. It is derived from the relative Cartier divisor's existing flatness field E.flat and the actual composite section map. Surjectivity of S → T comes from the original closed immersion. No flatness of the residue field, reducedness, or new quotient-flatness premise is assumed.

## Validation and retained first failure

The final producer passed at 19:53:32 UTC and the exact four-name audit at 19:53:44 UTC on 2026-10-16. All setup and compiler exits are zero, and setup/compiler stderr are empty. The four audit reports cover the checked Cartesian theorem, the official flat-quotient kernel equivalence, and the two new public endpoints. All use only propext, Classical.choice, and Quot.sound, with no sorryAx.

The first attempt failed on tensor-type elaboration, an affine base-change instance, native section-map aliases, and private-definition exposure. The repair explicitly instantiated the tensor inverse formula, used definitional tensor scalar multiplication, supplied the actual pullback IsAffineHom proof, unfolded the relevant aliases locally, named the evaluated square equality, and marked the private choice implementation with private_decl%. Public signatures, imports, assumptions and heartbeat settings are unchanged.

The initial failed source, execution, compiler diagnostics, partial setup and exact repair diff remain pinned in the compact receipt. Earlier source-only/uncompiled labels describe that preparation stage; the later successful execution records establish the checked status of the exact final source. Failed candidates and compiled artifacts are excluded from publication.

The active closure has eleven project sources: the new producer and audit plus nine accepted dependencies, all nine byte-identical to the parent. All 194 retained sources in the larger gate binding also match the parent. The fourteen producer artifact hashes and nine active dependency receipts were rechecked. No donor addition is needed. See the [compact checked receipt](../../verification/faltings-native-affine-meeting-kernel-20261016/CHECKED_RECEIPT.json) and [exact audit output](../../verification/faltings-native-affine-meeting-kernel-20261016/OriginalHorizontalMeetingAffineKernelAudit.log).

## Remaining geometric work

The native affine kernel/tensor comparison and its actual inclusion formula are now checked. Chartwise tilde/local-frame transport is still needed to prove local rank one of the full-fibre meeting ideal. Global ideal-sheaf gluing and naturality, and identification of the Euler restriction kernel with the intended Cartier/invertible twist, are not established here.

The full-fibre Euler/global weighted-sum result remains unchanged. Its carrier is still distinct from an individual-component insertion carrier. Individual-component zero-scheme/cycle comparison, component curve-RR and adjunction, principal-divisor/global arithmetic RR assembly, intrinsic constant-field degrees, higher vanishing, and actual determinant/analytic metric constructions remain open. No full arithmetic RR, whole-branch build or CI pass is claimed.
