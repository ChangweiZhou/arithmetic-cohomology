# Checked native two-term and graded tensor cores

The exact existing two-term kernel/cokernel, homotopy and quasi-isomorphism declarations now have an independently checked narrow core. The full degree-one cokernel, including torsion, is unchanged. The exact existing tensor-lattice and graded associativity declarations also pass in their own core.

The two producers and ordinary nine-report audit passed on 2026-10-13 under the unchanged 180-second/6500-MiB per-source limits. All reports use only propext, Classical.choice and Quot.sound (some use fewer). Five source-matched prerequisite families were reused; none was rebuilt.

The original TwoTermQuasiIso and Tensor modules retain all original imports and re-export the extracted declarations. Those broad compatibility facades remain uncompiled. Original geometric insertion-model attachment and graded two-order comparison remain separate from this checked algebraic cut. Detailed source-bound evidence stays local.
