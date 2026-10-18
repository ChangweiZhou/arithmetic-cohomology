import Iut.Multiradial.Spec
import FixedGluingRecovery

/-!
# Fixed-gluing transport using the current repository's orbit machinery

The imported upstream module is checked in isolation at commit
0fdaadca72db4e95854ad3daa4fc9fb6a42d7726. It is generic machinery: it does not
contain the genuine geometric multiradial algorithm. These theorems prove that
an originally marked theta representative survives functorial transport and
enlargement to *all* possible images. They do not identify its target reading
with the native q-pilot, construct the log-shift descent, or prove Corollary 3.12.

The `glue` below must be a morphism of the chosen input groupoid. A genuine
Theta-link is not automatically an isomorphism of processions. The required
descent to prime-strip input must first be constructed; its separate abstract
shape is checked by `descendedFixedGluing` in FixedGluingRecovery.lean.

`reg` is a final region/coarse-reading operation supplied after the formal
objects are available. It does not replace the intermediate stack-like objects
of the source by ordinary sets.
-/

namespace IutPaperRoute

open CategoryTheory Iut.Multiradial

universe u v w w'

variable {G : Type u} [Groupoid.{v} G]
variable {A : Type w'} [Group A]
variable {R : RawOutput.{u, v, w} G A} {alg : ∀ P, MRRep R P}

/-- Transport the original marked representative along the *given* gluing,
rather than selecting two unrelated native realizations. -/
theorem marked_seed_descends (hfun : IsFunctorialAlg R alg)
    {P Q : G} (glue : P ⟶ Q) (seed : R.F.obj P)
    (hseed : MRRep.mk seed = alg P) :
    MRRep.mk (R.F.map glue seed) = alg Q := by
  rw [← MRRep.transport_mk, hseed]
  exact hfun glue

/-- The transported original possibility survives enlargement to the full
(Ind1),(Ind2) family. No exact native-q-degree output is asserted. -/
theorem marked_region_in_descended_family (hfun : IsFunctorialAlg R alg)
    {P Q : G} (glue : P ⟶ Q) (seed : R.F.obj P)
    (hseed : MRRep.mk seed = alg P)
    {X : Type*} (reg : R.F.obj Q → Set X) :
    reg (R.F.map glue seed) ⊆ MRRep.possibleRegion reg (alg Q) := by
  rw [← marked_seed_descends hfun glue seed hseed]
  exact MRRep.reg_subset_possibleRegion reg _

/-- Adding (Ind3) subregions does not require selecting one exact output. -/
theorem marked_ind3_in_descended_family (hfun : IsFunctorialAlg R alg)
    {P Q : G} (glue : P ⟶ Q) (seed : R.F.obj P)
    (hseed : MRRep.mk seed = alg P)
    {X : Type*} (reg : R.F.obj Q → Set X) {S : Set X}
    (hS : S ∈ ind3Possible (reg (R.F.map glue seed))) :
    S ⊆ MRRep.possibleRegion reg (alg Q) := by
  rw [← marked_seed_descends hfun glue seed hseed]
  exact MRRep.subset_possibleRegion reg _ hS

/-- The full possible-image region is independent of a choice of weak
isomorphism. This is functorial orbit descent, not native degree calibration. -/
theorem marked_family_independent_of_iso {P Q : G} (f g : P ⟶ Q)
    (seed : R.F.obj P) {X : Type*} (reg : R.F.obj Q → Set X) :
    MRRep.possibleRegion reg (MRRep.mk (R.F.map f seed)) =
      MRRep.possibleRegion reg (MRRep.mk (R.F.map g seed)) := by
  rw [← MRRep.transport_mk, ← MRRep.transport_mk,
    MRRep.transport_eq_transport f g]

end IutPaperRoute
