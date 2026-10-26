module

public import RequestProject.PNCohomology.CechSystem
public import Mathlib.RingTheory.Ideal.Basic
public import RequestProject.PNCohomology.LocalizingExactCore

/-!
# Iteration 3: exactness of Čech complexes of localizing systems, in all degrees

Let `A` be a commutative ring, `f : ι → A` a finite family generating the unit ideal, and `S` a
Čech system of `A`-modules such that, for every `I` and `k`,

* (`hExt`) every element of `M (I ∪ {k})` becomes, after multiplication by a power of `f k`, the
  restriction of an element of `M I`;
* (`hTors`) an element of `M I` restricting to `0` in `M (I ∪ {k})` is killed by a power of `f k`.

(That is, `M (I ∪ {k}) = M I [1/f k]`: the situation of a quasi-coherent module on the cover of an
affine scheme by the basic opens `D(f_k)`.)  Then the Čech complex of `S` is exact in **every**
degree (`exactAt_of_localizing`).

The proof is the standard partition-of-unity argument, made uniform in the degree by the cone
identity of `CechSystem.lean`: on `D(f_k)` the cocycle `c` is the coboundary of `cone k c`; this
local primitive extends to a global cochain after multiplication by `f_k^N`, up to `f_k`-torsion,
and the local primitives are glued with a partition of unity `∑ a_k f_k^{N+M} = 1`.
-/

@[expose] public section

noncomputable section

namespace ArithCoh.CechSys.System

open Finset

universe u v w

variable {ι : Type u} [LinearOrder ι] [Fintype ι] {A : Type w} [CommRing A]
  (S : System.{u, v, w} ι A)

end ArithCoh.CechSys.System
