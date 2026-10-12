# DRR: original two-partition overlap trace (2026-10-11)

**Status: uncompiled Lean source candidate.** No new GitHub Actions run
or local Lean compiler receipt.

New proof: `RequestProject/Archimedean/ComplexFibreSerrePartitionOverlap.lean`.
The already constructed metric-free Serre integral is definitionally the
original partition-weighted wedge sum. Given independent actual finite
partitions P and Q, any i in P, j in Q and a measurable subset s of the
genuine chart overlap, the receiver's ORIGINAL partition weight satisfies

  Q.weight j (phi_i.symm z)
    = Q.weight j (phi_j.symm (T_ij z)),

because the literal restricted charts preserve the same point of the
original complex curve. Combining this identity with the previously
proved `complexFibreSerreWedgeIntegral_change_chart` establishes
equality of the corresponding overlap integrals.

This is noncircular pairwise transport, not full partition independence.
A global double-sum and common-refinement proof still must account for
support/measurability and finite sums. The algebraic conormal/ambient
adjunction comparison, normalized cup/residue trace, H0 GAGA, and
integral-to-complex determinant map are separately open.

Focused audit:
`RequestProject/Verification/ComplexFibreSerrePartitionOverlapAudit.lean`.

    lake build --no-cache RequestProject.Verification.ComplexFibreSerrePartitionOverlapAudit
