module
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dual.Defs

/-! A local free frame gives an explicit determinant frame by exterior product.
This is a local construction; it does not choose bases of globally nonfree modules. -/
@[expose] public section
noncomputable section
namespace ArithCoh.RelativeCanonical
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def topExteriorIndex (n : ℕ) : Set.powersetCard (Fin n) n :=
  ⟨Finset.univ, by simp⟩

def topExteriorIndexUnique (n : ℕ) : Unique (Set.powersetCard (Fin n) n) where
  default := topExteriorIndex n
  uniq s := by
    apply Subtype.ext
    apply Finset.eq_univ_of_card
    simpa using s.property

/-- The normalized determinant coordinate furnished by a genuine local frame. -/
def determinantFrame {n : ℕ} (b : Module.Basis (Fin n) R M) :
    (⋀[R]^n M) ≃ₗ[R] R := by
  letI := topExteriorIndexUnique n
  exact (b.exteriorPower n).equivFun.trans (LinearEquiv.funUnique _ R R)

@[simp] theorem determinantFrame_generator {n : ℕ} (b : Module.Basis (Fin n) R M) :
    determinantFrame b ((b.exteriorPower n) (topExteriorIndex n)) = 1 := by
  change (b.exteriorPower n).equivFun ((b.exteriorPower n) (topExteriorIndex n))
    (topExteriorIndex n) = 1
  rw [Module.Basis.equivFun_self, if_pos rfl]

/-- The normal determinant has the dual, rather than the same, transition convention. -/
def dualDeterminantFrame {n : ℕ} (b : Module.Basis (Fin n) R M) :
    Module.Dual R (⋀[R]^n M) ≃ₗ[R] R :=
  (determinantFrame b).symm.dualMap.trans (LinearMap.ringLmapEquivSelf _ _ _)

@[simp] theorem dualDeterminantFrame_apply {n : ℕ}
    (b : Module.Basis (Fin n) R M) (φ : Module.Dual R (⋀[R]^n M)) :
    dualDeterminantFrame b φ = φ ((determinantFrame b).symm 1) := rfl

/-- Evaluation is multiplication of the two normalized determinant coordinates. -/
theorem determinantFrame_evaluation {n : ℕ} (b : Module.Basis (Fin n) R M)
    (φ : Module.Dual R (⋀[R]^n M)) (v : ⋀[R]^n M) :
    φ v = dualDeterminantFrame b φ * determinantFrame b v := by
  have hv : v = (determinantFrame b v) • (determinantFrame b).symm 1 := by
    apply (determinantFrame b).injective
    simp
  calc
    φ v = φ ((determinantFrame b v) • (determinantFrame b).symm 1) := congrArg φ hv
    _ = (determinantFrame b v) * φ ((determinantFrame b).symm 1) := by rw [map_smul]; rfl
    _ = _ := by rw [dualDeterminantFrame_apply, mul_comm]

end ArithCoh.RelativeCanonical
