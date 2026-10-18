# Checked maximal signed-Haar adjoint graph — 2026-10-13

The existing `WentworthCircleAbsDAdjointPair` source at `f680fe4090eecc8ece94cf3f62f39ef68a7803c5` passed unchanged, followed by its own ordinary three-report audit. The checks reused four exact retained circle families and rebuilt no prerequisites.

`coeff_eq_inner_mode`, `absD_adjoint_pair_forces_graph` and `absD_adjoint_pair_iff_graph` are checked on the actual probability-Haar complex L² circle and the original maximal, two-sided, weighted Fourier domain. Testing the adjoint relation against every signed basis mode proves domain membership and equality to the proposed output. Both Fourier orientations and the constant mode are retained.

The producer took 3.786 seconds and its ordinary audit 11.743 seconds, under 180 seconds/source, 6500 MiB virtual memory and one thread. Every report used only `propext`, `Classical.choice` and `Quot.sound`. Detailed source, setup, artifact and compiler evidence is retained locally.

This is the maximal-circle-operator adjoint characterization needed for the partial-operator/perturbation interface. It does not by itself validate the geometric exterior DtN comparison or determinant gluing.

## Fresh integration boundary

The incoming source chain now contains the actual complex geometric DtN four-rank-one-family decomposition and nuclear mass estimates. Separately, the full-disk plumbing chain at the inspected pin supplies joint `fullRawSewing_continuous` and unconditional `fullProjection_compactPreimage` on the actual moving-cut family, including the central parameter. These larger chains remain source-only in this review. The remaining stated plumbing gates include total-space Hausdorffness, analytic properness/flatness and the central analytic stalk; the nuclear presentation still needs its Schatten/Fredholm determinant integration. No full-branch acceptance is claimed.
