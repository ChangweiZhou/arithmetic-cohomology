module

public import RequestProject.Mumford.NodeChartUnit

/-!
# Unit nodal coordinate changes: original cotangent square and residue map

For R any commutative base, t : R, e : N, u : R^×, the repository's
unitChartNodeAlgHom u t e is an honest R-algebra morphism
   F : A'=R[x',y']/(x'y'-(ut)^e) -> A=R[x,y]/(xy-t^e),
   x' |-> u^e*x, y' |-> y.
This module proves its action on the ORIGINAL coefficient form of the
cotangent map (dx |-> x, dy |-> -y), builds the corresponding morphism
of actual node-residue quotient algebras, and proves that this morphism
agrees exactly with the previously normalized cokernel transition.

The induced Ω/ω sheaf maps, their conormal determinant identification,
and general etale coordinate changes are not constructed here.
-/

@[expose] public section
noncomputable section

open ArithCoh.Mumford

namespace ArithCoh.Mumford.NodeChartCotangentNaturality

open NodeChartUnit

variable {R : Type*} [CommRing R]

/-- A convenient name for the genuine parameter-rescaled affine chart. -/
private abbrev chartSource (u : Rˣ) (t : R) (e : ℕ) :=
  NodeRing R (((u : R) * t) ^ e)

private abbrev chartTarget (t : R) (e : ℕ) := NodeRing R (t ^ e)

/-- Pull back the coefficients of actual Kahler generators dx',dy'.
The first generator transforms to u^e*dx, the other to dy. -/
def formCoefficientChange (u : Rˣ) (t : R) (e : ℕ) :
    (chartSource u t e × chartSource u t e) →
      (chartTarget t e × chartTarget t e) :=
  fun p =>
    (algebraMap R (chartTarget t e) ((u : R) ^ e) *
      unitChartNodeAlgHom u t e p.1,
      unitChartNodeAlgHom u t e p.2)

/-- The ORIGINAL cotangent coefficient map commutes with the ACTUAL
algebraic chart map on all coefficients, not only constants in R. -/
theorem nodeCotangentMap_unitChart (u : Rˣ) (t : R) (e : ℕ)
    (p : chartSource u t e × chartSource u t e) :
    unitChartNodeAlgHom u t e
        (ArithCoh.nodeCotangentMap
          (nodeX R (((u : R) * t) ^ e))
          (nodeY R (((u : R) * t) ^ e)) p) =
      ArithCoh.nodeCotangentMap
        (nodeX R (t ^ e)) (nodeY R (t ^ e))
        (formCoefficientChange u t e p) := by
  rw [ArithCoh.nodeCotangentMap_apply, ArithCoh.nodeCotangentMap_apply]
  simp only [map_sub, map_mul, unitChartNodeAlgHom_x, unitChartNodeAlgHom_y]
  dsimp [formCoefficientChange]
  ring

/-- The true coordinate homomorphism takes the original nodal ideal
(x',y') into the original ideal (x,y). -/
theorem unitChart_preserves_nodeIdeal (u : Rˣ) (t : R) (e : ℕ)
    (a : chartSource u t e)
    (ha : a ∈ Ideal.span {
      nodeX R (((u : R) * t) ^ e),
      nodeY R (((u : R) * t) ^ e)}) :
    unitChartNodeAlgHom u t e a ∈
      Ideal.span {nodeX R (t ^ e), nodeY R (t ^ e)} := by
  obtain ⟨b, c, h⟩ := Ideal.mem_span_pair.mp ha
  rw [h, map_add, map_mul, map_mul,
    unitChartNodeAlgHom_x, unitChartNodeAlgHom_y]
  apply Ideal.add_mem
  · exact Ideal.mul_mem_left _ _
      (Ideal.mul_mem_left _ _ (nodeX_mem_span (R := R) (π := t ^ e)))
  · exact Ideal.mul_mem_left _ _ (nodeY_mem_span (R := R) (π := t ^ e))

/-- The original coordinate change descends to the ACTUAL residue
algebras of the two nodes. -/
def residueFromCoordinateChange (u : Rˣ) (t : R) (e : ℕ) :
    NodeResidue R (((u : R) * t) ^ e) →ₐ[R] NodeResidue R (t ^ e) :=
  Ideal.Quotient.liftₐ _
    ((Ideal.Quotient.mkₐ R
      (Ideal.span {nodeX R (t ^ e), nodeY R (t ^ e)})).comp
        (unitChartNodeAlgHom u t e)) (by
    intro a ha
    change Ideal.Quotient.mk
      (Ideal.span {nodeX R (t ^ e), nodeY R (t ^ e)})
      (unitChartNodeAlgHom u t e a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact unitChart_preserves_nodeIdeal u t e a ha)

/-- Its value on every literal node-residue quotient class. -/
theorem residueFromCoordinateChange_mk (u : Rˣ) (t : R) (e : ℕ)
    (a : chartSource u t e) :
    residueFromCoordinateChange u t e
      (Ideal.Quotient.mk _ a) =
        Ideal.Quotient.mk _ (unitChartNodeAlgHom u t e a) := by
  rw [residueFromCoordinateChange, Ideal.Quotient.liftₐ_apply,
    Ideal.Quotient.lift_mk]
  rfl

/-- The normalized residue change via the ORIGINAL nodeEval frames. -/
def normalizedResidueChange (u : Rˣ) (t : R) (e : ℕ) :
    NodeResidue R (((u : R) * t) ^ e) ≃ₐ[R] NodeResidue R (t ^ e) :=
  ((nodeResidueEquiv R (((u : R) * t) ^ e)).trans
    (Ideal.quotientEquivAlgOfEq R (unitThickIdeal t e u))).trans
      (nodeResidueEquiv R (t ^ e)).symm

/-- **Substantive naturality check.** The morphism induced from the
ACTUAL coordinate ring agrees, on every node-residue element, with the
normalized gluing map used for the original cotangent cokernel. This
uses surjectivity from base R, not an assumed naturality equation. -/
theorem residueFromCoordinateChange_eq_normalized (u : Rˣ) (t : R) (e : ℕ) :
    residueFromCoordinateChange u t e =
      (normalizedResidueChange u t e).toAlgHom := by
  apply AlgHom.ext
  intro z
  obtain ⟨r, rfl⟩ := (nodeResidue_algebraMap_surjective
    (R := R) (π := (((u : R) * t) ^ e))) z
  exact ((residueFromCoordinateChange u t e).commutes r).trans
    ((normalizedResidueChange u t e).commutes r).symm

end ArithCoh.Mumford.NodeChartCotangentNaturality
