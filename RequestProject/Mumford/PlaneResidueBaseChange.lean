module

public import RequestProject.Mumford.PlaneSmoothResidue

/-! The actual localized residue functional is extension of the actual global
functional. This gives the local normalization a base-change description. -/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.PlaneResidueBaseChange

open PlaneSmoothResidue

variable (R : Type*) [CommRing R] (F : Ambient R)

local instance : Module (PlaneRing R F) (PlaneRing R F) := Semiring.toModule
local instance : DistribMulAction (PlaneRing R F) (PlaneRing R F) :=
  (Semiring.toModule : Module (PlaneRing R F) (PlaneRing R F)).toDistribMulAction
local instance : Module (PlaneRing R F) (DerivativeChart R F) := Algebra.toModule
local instance : Module (DerivativeChart R F) (DerivativeChart R F) := Semiring.toModule
local instance : DistribMulAction (DerivativeChart R F) (DerivativeChart R F) :=
  (Semiring.toModule : Module (DerivativeChart R F) (DerivativeChart R F)).toDistribMulAction

/-- The genuine scalar extension of the original residue functional. -/
def extendedResidue :
    (DerivativeChart R F ⊗[PlaneRing R F] Ω[PlaneRing R F⁄R]) →ₗ[DerivativeChart R F]
      DerivativeChart R F :=
  (TensorProduct.AlgebraTensorModule.rid (PlaneRing R F)
    (DerivativeChart R F) (DerivativeChart R F)).toLinearMap.comp
    (TensorProduct.AlgebraTensorModule.lTensor (DerivativeChart R F)
      (DerivativeChart R F) (residueMap R F))

@[simp] theorem extendedResidue_tmul (b : DerivativeChart R F) (η : Ω[PlaneRing R F⁄R]) :
    extendedResidue R F (b ⊗ₜ η) = residueMap R F η • b := rfl

theorem chartGradientMap_tmul (b : DerivativeChart R F) (e : Forms R F) :
    chartGradientMap R F (b ⊗ₜ e) =
      algebraMap (PlaneRing R F) (DerivativeChart R F) (gradientMap R F e) * b := by
  simp only [chartGradientMap_apply, chartFormsBasis, Module.Basis.baseChange_repr_tmul,
    gradientMap_apply, chartPartial, map_sub, map_mul, Algebra.smul_def]
  ring

/-- The localization residue and the genuine scalar extension agree exactly. -/
theorem chartResidueMap_baseChange :
    (chartResidueMap R F).comp (chartDifferentials R F).toLinearMap =
      extendedResidue R F := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro b η
  obtain ⟨e, rfl⟩ := formsMap_surjective R F η
  change chartResidueMap R F (chartFormsMap R F (b ⊗ₜ e)) =
    extendedResidue R F (b ⊗ₜ formsMap R F e)
  rw [chartResidueMap_formsMap, chartGradientMap_tmul, extendedResidue_tmul,
    residueMap_formsMap]
  exact (Algebra.smul_def _ _).symm

end ArithCoh.Mumford.PlaneResidueBaseChange
