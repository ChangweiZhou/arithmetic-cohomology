import SourceFrobenioidOrbitBase
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Actual transport of connected cover categories by topological group isomorphisms

IUT I §0p35: full category isomorphisms correspond to continuous OUTER
group isomorphisms. This file constructs the actual cover transport for
EVERY topological group isomorphism, on all open subgroups and equivariant
maps. It does not restrict to isomorphisms induced by field maps.
The source outer/natural-iso quotient is retained in the prime-strip class.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOrbitTransport
open CategoryTheory Iut.Frobenioid

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
variable (σ : G ≃ₜ* H)

/-- Every actual open subgroup is transported, with its open topology retained. -/
def object (A : OrbitObj G) : OrbitObj H :=
  ⟨A.H.map σ.toMulEquiv.toMonoidHom, by
    change IsOpen (σ '' (A.H : Set G))
    exact σ.toHomeomorph.isOpenMap _ A.isOpen⟩

/-- The genuine map on quotient covering sets. -/
def quotientEquiv (A : OrbitObj G) : G ⧸ A.H ≃ H ⧸ (object σ A).H where
  toFun := Quotient.map σ (by
    intro a b hab
    apply QuotientGroup.leftRel_apply.mpr
    change (σ a)⁻¹ * σ b ∈ A.H.map σ.toMulEquiv.toMonoidHom
    rw [← map_inv, ← map_mul]
    exact ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab, rfl⟩)
  invFun := Quotient.map σ.symm (by
    intro a b hab
    apply QuotientGroup.leftRel_apply.mpr
    obtain ⟨x,hx,he⟩ := QuotientGroup.leftRel_apply.mp hab
    change (σ.symm a)⁻¹ * σ.symm b ∈ A.H
    rw [← map_inv, ← map_mul, ← he]
    change σ.symm (σ x) ∈ A.H
    rw [σ.symm_apply_apply]
    exact hx)
  left_inv x := by
    induction x using QuotientGroup.induction_on with
    | H x => exact congrArg QuotientGroup.mk (σ.symm_apply_apply x)
  right_inv x := by
    induction x using QuotientGroup.induction_on with
    | H x => exact congrArg QuotientGroup.mk (σ.apply_symm_apply x)

@[simp] theorem quotientEquiv_mk (A : OrbitObj G) (g : G) :
    quotientEquiv σ A (QuotientGroup.mk g) = QuotientGroup.mk (σ g) := rfl

/-- The actual covering actions intertwine with the ENTIRE group isomorphism. -/
theorem quotientEquiv_smul (A : OrbitObj G) (g : G) (x : G ⧸ A.H) :
    quotientEquiv σ A (g • x) = σ g • quotientEquiv σ A x := by
  induction x using QuotientGroup.induction_on with
  | H x => simpa only [MulAction.Quotient.smul_mk, quotientEquiv_mk, smul_eq_mul] using
      congrArg QuotientGroup.mk (map_mul σ g x)

/-- The inverse covering map is equivariant for the inverse group isomorphism. -/
theorem quotientEquiv_symm_smul (A : OrbitObj G) (h : H) (x : H ⧸ (object σ A).H) :
    (quotientEquiv σ A).symm (h • x) = σ.symm h • (quotientEquiv σ A).symm x := by
  apply (quotientEquiv σ A).injective
  rw [quotientEquiv_smul, σ.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Transport retains EVERY genuine equivariant covering arrow. -/
def map {A B : OrbitObj G} (f : A ⟶ B) : object σ A ⟶ object σ B where
  toFun x := quotientEquiv σ B (f.toFun ((quotientEquiv σ A).symm x))
  map_smul h x := by
    rw [quotientEquiv_symm_smul, f.map_smul, quotientEquiv_smul, σ.apply_symm_apply]

/-- Actual full-base transport functor on the connected arithmetic covering categories. -/
def functor : OrbitObj G ⥤ OrbitObj H where
  obj := object σ
  map := map σ
  map_id A := by
    apply OrbitHom.ext
    funext x
    exact (quotientEquiv σ A).apply_symm_apply x
  map_comp f g := by
    apply OrbitHom.ext
    funext x
    change quotientEquiv σ _ (g.toFun (f.toFun _)) = quotientEquiv σ _
      (g.toFun ((quotientEquiv σ _).symm (quotientEquiv σ _ (f.toFun _))))
    rw [Equiv.symm_apply_apply]

end Iut.SourceFaithful.ActualOrbitTransport

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualOrbitTransport.object
#print axioms Iut.SourceFaithful.ActualOrbitTransport.quotientEquiv
#print axioms Iut.SourceFaithful.ActualOrbitTransport.quotientEquiv_mk
#print axioms Iut.SourceFaithful.ActualOrbitTransport.quotientEquiv_smul
#print axioms Iut.SourceFaithful.ActualOrbitTransport.quotientEquiv_symm_smul
#print axioms Iut.SourceFaithful.ActualOrbitTransport.map
#print axioms Iut.SourceFaithful.ActualOrbitTransport.functor
