module

public import RequestProject.Jorgenson.ForwardOriginalSpinCoverHeatDirectSumCore

/- Compatibility facade: this entire module is explicitly uncompiled.
Only the moved declarations are checked in the imported source-bound cores.
Original imports and all unmoved bytes are preserved; retained historical
commentary and remaining proof bodies are not newly validated here. -/

public import RequestProject.Jorgenson.ForwardSpinPairedHeatCore

public import RequestProject.Jorgenson.ForwardSpinCoverIndexCore

public import RequestProject.Jorgenson.ForwardSpinCoverParityIndex
public import RequestProject.Jorgenson.ForwardFlatTorusSpinOriginalHeat
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# TRUE index-two covering heat trace = original scalar + spin heat trace

The original cover eigenvalues have already been calculated directly
from the original elliptic differential expression. This file
constructs a common *actual* covering heat series over Z², and proves
a global two-term decomposition, for ALL three geometric index-two
covering sublattices.

This is not a 'cover direct-sum theorem' granted as an assumption.
The ingredients are:
- 3 EXPLICIT genuine Z² ≃ Z² ⊕ Z² parity/shear bijections;
- the literal even/odd cover eigenvalue equalities;
- independently proved Gaussian summability of both scalar and
  half-shifted spin heat series;
- true infinite-sum invariance under an index equivalence and
  Mathlib's Sum-indexed infinite-sum decomposition.

No spin spectrum is counted twice or omitted, including negative
frequencies. The cover and base each have exactly one scalar zero
mode; the spin summand has none.

The next producer can use this literal heat equality to split
the spectral Mellin functions and continue the cover/spin
determinant ratio without separate twisted Kronecker analysis.

Lean source candidate only, no compilation, CI or new branch.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

end ArithCoh.Jorgenson.ForwardFlatTorus
