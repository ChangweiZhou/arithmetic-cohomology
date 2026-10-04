module

public import RequestProject.SerreLambda.ExtGlobalConormalRestriction

/-! The original geometric conormal class map is semilinear for the actual
map on structure-sheaf sections. These laws retain its original definition. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} (i : X ⟶ Y)

/-- The actual ideal-to-conormal class section map, with its literal scalar map. -/
def immersionConormalClassMap (U : Y.Opens) :
    RingHom.ker (i.app U).hom →ₛₗ[(i.app U).hom]
      Γ(immersionConormalSheaf i, i ⁻¹ᵁ U) where
  toFun := immersionConormalClassSection i U
  map_add' x y := by
    unfold immersionConormalClassSection
    rw [map_add, map_add]
  map_smul' r x := by
    unfold immersionConormalClassSection
    rw [map_smul, Scheme.Modules.Hom.app_smul]
    rfl

@[simp] theorem immersionConormalClassMap_apply (U : Y.Opens)
    (x : RingHom.ker (i.app U).hom) :
    immersionConormalClassMap i U x = immersionConormalClassSection i U x := rfl

/-- Ambient coefficients act through the actual structure-sheaf homomorphism. -/
theorem immersionConormalClassSection_smul (U : Y.Opens)
    (r : Γ(Y, U)) (x : RingHom.ker (i.app U).hom) :
    immersionConormalClassSection i U (r • x) =
      (i.app U).hom r • immersionConormalClassSection i U x :=
  (immersionConormalClassMap i U).map_smulₛₗ r x

theorem immersionConormalClassSection_add (U : Y.Opens)
    (x y : RingHom.ker (i.app U).hom) :
    immersionConormalClassSection i U (x + y) =
      immersionConormalClassSection i U x + immersionConormalClassSection i U y :=
  (immersionConormalClassMap i U).map_add x y

/-- Literal linear relations among ideal elements remain the same relations
among the original global conormal class sections. -/
theorem immersionConormalClassSection_sum_smul (U : Y.Opens) {n : ℕ}
    (r : Fin n → Γ(Y, U)) (x : Fin n → RingHom.ker (i.app U).hom) :
    immersionConormalClassSection i U (∑ b, r b • x b) =
      ∑ b, (i.app U).hom (r b) • immersionConormalClassSection i U (x b) := by
  change immersionConormalClassMap i U (∑ b, r b • x b) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact immersionConormalClassSection_smul i U (r b) (x b)

end ArithCoh.SerreLambda
