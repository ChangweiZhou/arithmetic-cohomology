# Round 4E-A: finiteness calibration

Status: proof candidates written; independent Lean compilation pending completion
of the untouched Round 4D baseline. Do not cite these additions as verified yet.

## Intended new endpoints

- `FiniteProjectiveModel.finite_H1`: a finite projective model implies finite
  degree-one cohomology, retaining torsion
- `FiniteProjectiveModel.finite_H0`: over a Noetherian ring it also implies finite
  degree-zero cohomology
- `nonempty_finiteProjectiveModel_iff`: over a Dedekind domain, with torsion-free
  degree-zero cohomology, model existence is equivalent to the two finiteness
  conditions; this makes the C7 boundary explicit
- `p1BaseH0Equiv`, `p1BaseH1Equiv`: actual derived sheaf cohomology with the
  geometric base action is R-linearly equivalent to explicit finite free modules
- `p1Base_finite_H0`, `p1Base_finite_H1`, `p1Base_finiteness`: the projective-line
  C7 statements use the base ring itself and have no cohomology-finiteness input

Regression examples cover O(0), O(-1), O(-2), O(2), O(-4) and specialization to
rings of integers. The new audit includes explicit receipts for these endpoints and the additional
graded-piece, standard-cover and actual-HR boundary prerequisites.
See `PROJECTIVE_API_AUDIT.md` for the exact next geometric dependency.

These results organize and extend the existing explicit projective-line
calibration. They do not prove proper-cohomology finiteness for general curves.
No existing theorem statement or proof is weakened or removed.

Additional candidates now include finite homogeneous polynomial pieces and the
finite standard affine cover of actual Pᴺ. These are prerequisites, not a
replacement for the requested actual sheaf-cohomology calculation.
