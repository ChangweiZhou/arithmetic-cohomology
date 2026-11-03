# Wentworth signed-Haar symmetry check

The unchanged `WentworthCircleAbsDSymmetric` producer now passes a focused Lean 4.28.0 check. Its ordinary-import audit confirms three endpoints: `absD_hermitian_symmetric`, `absD_real_symmetric`, and `absD_energy_im_zero`. Each recursive report contains only `propext`, `Classical.choice`, and `Quot.sound`.

These concern the genuine maximal two-sided Fourier multiplier on probability-Haar L2, retaining the actual domain and all signed frequencies. The three existing Fourier/domain/closed-graph prerequisite families were reused with matching source and artifact evidence; no project prerequisites were rebuilt. The producer and audit took 4.863 and 9.005 seconds under the unchanged 180-second, 6500-MiB, single-thread limits.

The source pin was `76542ca81b02213b204e5f079c0e317b201a5ebd`. This validates a prerequisite of the incoming H2/H1 and complex geometric DtN work. It does not validate that downstream chain, assert geometric self-adjointness, or supply a Schatten/Fredholm determinant theorem. Detailed source/configuration/artifact bindings and compiler evidence remain local.
