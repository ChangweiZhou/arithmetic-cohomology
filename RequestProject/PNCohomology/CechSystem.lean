module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic
public import RequestProject.PNCohomology.CechSystemConeCore
public import RequestProject.PNCohomology.CechSystemCore
public import RequestProject.PNCohomology.CechSystemExactnessCore
public import RequestProject.PNCohomology.CechSystemPairCore

/-!
# Iteration 3: alternating Čech systems indexed by finite sets

A *Čech system* over a finite linearly ordered index type `ι` is a family of `R`-modules `M I`
indexed by `I : Finset ι`, with `R`-linear "restriction" maps `ρ : M I → M J` for `I ⊆ J`
(functorial).  The basic example is `M I = F(⋂_{i ∈ I} Uᵢ)` for a sheaf `F` and a finite family of
opens; then `M ∅` is the augmentation term.

* `sgn i I = (-1)^{#{k ∈ I | k < i}}` is the sign of inserting `i` into `I`;
* `System.d` is the alternating differential
  `(d c)_J = ∑_{i ∈ J} sgn i (J \ {i}) • ρ (c (J \ {i}))`, on *all* cochains `∀ I, M I` (it
  raises the cardinality by one);
* `System.d_d : d ∘ d = 0` **(C1)**;
* `System.cone_identity`: the "insert `k`" contraction identity, the combinatorial heart of every
  contracting homotopy in this iteration (local contractions of Čech complexes, the
  partition-of-unity argument for localizing systems, and the Laurent monomial complexes).

A cochain is *of cardinality `n`* (`Conc n c`) if it vanishes off the sets of cardinality `n`; a
Čech `q`-cochain has cardinality `q + 1`.
-/

@[expose] public section

noncomputable section

namespace ArithCoh.CechSys

open Finset

universe u v w

variable {ι : Type u} [LinearOrder ι]

/-! ### Signs -/

@[simp] lemma sgn_empty (i : ι) : sgn i (∅ : Finset ι) = 1 := by simp [sgn]

/-! ### Systems -/

attribute [instance] System.grp System.mod

namespace System

variable {R : Type w} [CommRing R] (S : System.{u, v, w} ι R)

variable {S}

omit [LinearOrder ι] in
omit [LinearOrder ι] in
variable (S)

/-! ### Cardinality bookkeeping -/

variable {S}

omit [LinearOrder ι] in
omit [LinearOrder ι] in
omit [LinearOrder ι] in
omit [LinearOrder ι] in
variable (S)

/-! ### Support in a subset of the index type -/

/-! ### The cone (insert `k`) identity -/

end System

end ArithCoh.CechSys
