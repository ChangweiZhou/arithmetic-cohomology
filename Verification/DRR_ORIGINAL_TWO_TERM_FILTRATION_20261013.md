# Checked original two-term insertion and graded filtration

The exact existing insertion and filtration declarations now pass with independent narrow imports. The actual off-diagonal extension differential is retained, the split-to-middle map is a quasi-isomorphism on the full kernel and cokernel, and both integral splitting choices are eliminated from the determinant insertion map.

The same check verifies the full tensor-map filtration identity and its canonical projective-section form. The Koszul sign equality is derived from the actual row ranks, rather than supplied as a premise. These results use the given literal degreewise exact rows and filtration squares.

Two producer checks and the ordinary nine-report audit passed on 2026-10-13 under the unchanged 180-second/6500-MiB per-source limits. All nine reports use only propext, Classical.choice and Quot.sound. The sixteen-source closure reused thirteen source-matched prerequisite families without rebuilding them.

The original TwoTerm and FiltrationTwoTerm modules retain their original imports and re-export the extracted declarations; those broad compatibility facades remain uncompiled. This does not yet certify the original geometric finite models or the E/F-versus-F/E quotient-defect comparison. Detailed source-bound evidence remains local.
