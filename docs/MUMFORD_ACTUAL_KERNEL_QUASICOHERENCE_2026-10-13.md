# Actual kernel quasicoherence checkpoint

The original categorical kernel is now proved quasicoherent on an arbitrary scheme when its source and target module sheaves are quasicoherent. The proof constructs the actual affine kernel presentations and transports them through the original open-restriction comparison; it does not assume quasicoherence of the desired kernel.

Checked Lean sources: RestrictionKernelsCore, AffineKernelPresentationCore and KernelQuasicoherentCore. The ordinary KernelQuasicoherentCoreAudit reports only propext, Classical.choice and Quot.sound at all six endpoints.

The three original compatibility facades retain all prior imports and the finite-presentation tails. Those facades remain uncompiled. The unrelated finite-presentation transport instance stays unchanged in KernelClosure; it is not part of the checked quasicoherence core.

Next geometric obligation: derive quasicoherence of the literal closed-immersion pushforward and embedding ideal, then attach the original arithmetic conormal and omega frames. Unrelated-cover coherence, fixed-reference integral descent, canonical global Mumford section orders/base-unit normalization, and full DRR remain open. Detailed verification records are retained locally.
