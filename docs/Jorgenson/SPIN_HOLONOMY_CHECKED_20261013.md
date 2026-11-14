# Checked original half-spin lattice holonomy

The actual complex-exponential half-spin plane waves now have checked character laws for both primitive translations and all signed integer lattice turns. Their multipliers are derived as the genuine Boolean characters `1` or `-1`, with square one; they are not supplied as transition-value premises.

The ordinary five-report audit covers `halfSpinHolonomy_sq`, `spinHalfFrequency_exp_character`, `spinHalfPlaneWave_x_holonomy`, `spinHalfPlaneWave_y_holonomy`, and `spinHalfPlaneWave_lattice_holonomy` in `ArithCoh.Jorgenson.ForwardFlatTorus`. It reports only the standard axioms. The producer and audit passed separately under the unchanged 180-second/6500-MiB limits. Detailed source/setup/terminal bindings remain local.

The two proof-only repairs normalize the integer character using the actual exponential theorem and expose the true half-frequency before rewriting. Statements and imports remain unchanged. The checked half-spin differential spectrum and positive gap are already published at `43db8164ad591ad88718e1031628fb66c675d1f7`.

Next: validate the original index-two cover mode formulas and exhaustive parity/shear bijections over their narrow retained prerequisites, then construct completeness of the actual geometric deck-odd Fourier family. The intrinsic Dolbeault/Sobolev domain, full original scalar-to-adjoint-square specialization and canonical Quillen normalization remain open. This check does not construct a global spin family.
