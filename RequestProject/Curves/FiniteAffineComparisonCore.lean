module

public import RequestProject.Curves.FiniteAffineCover
public import RequestProject.SheafCohomology.AbelianSheafExt

/-!
# Local shim for `origin/codex/mumford-branch:RequestProject/Curves/FiniteAffineComparisonCore.lean`

The branch file defines `ModuleTrivialOn.toTrivialOn`, `affine_vanishing_H1`,
`cover_cechH0_equiv` and `cover_cechH1_equiv`; in this tree these declarations (with identical
statements and bodies) live in `RequestProject.Curves.FiniteAffineCover`. Copying the branch file
(and its `FiniteCechCore`/`FlasqueCore`/`SchemeCechCore` split) would redeclare them, so this
module re-exports the local file instead.
-/
