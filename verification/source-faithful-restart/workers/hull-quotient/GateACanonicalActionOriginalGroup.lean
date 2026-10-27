import GateACanonicalActionOriginalChain
import GateACanonicalActionChainLaws
/-! SOURCE ONLY. Group laws for the literal original Ωw coefficient-chain
construction; no native action, prescribed line lift, or E is substituted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace Iut.SourceFaithful.GateACanonicalActionOriginalGroup
open GateASourceConstTower.Actual GateASourceLineNodePullback ActualNativeTateBase
  GateACanonicalActionOriginalAdapter GateACanonicalActionOriginalPhase
  GateACanonicalActionOriginalChain GateACanonicalActionOriginalInputs
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

private theorem coefficient_mul (σ τ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) :
    (originalIntegerAction D w htwo hw σ N).toRingHom.comp
      (originalIntegerAction D w htwo hw τ N).toRingHom =
        (originalIntegerAction D w htwo hw (σ*τ) N).toRingHom :=
  congrArg (fun e ↦ e.toRingHom) (originalIntegerAction_mul D w htwo hw σ τ N).symm

private theorem phase_power (σ τ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (j : ℤ) :
    originalIntegerAction D w htwo hw σ N
      ((originalPhase D w htwo hw τ N ^ j : ((actualTower D w htwo hw).R N)ˣ) :
        (actualTower D w htwo hw).R N) *
      ((originalPhase D w htwo hw σ N ^ j : ((actualTower D w htwo hw).R N)ˣ) :
        (actualTower D w htwo hw).R N) =
      ((originalPhase D w htwo hw (σ*τ) N ^ j : ((actualTower D w htwo hw).R N)ˣ) :
        (actualTower D w htwo hw).R N) := by
  have h : Units.map (originalIntegerAction D w htwo hw σ N).toMonoidHom
      (originalPhase D w htwo hw τ N ^ j) * originalPhase D w htwo hw σ N ^ j =
      originalPhase D w htwo hw (σ*τ) N ^ j := by
    rw [map_zpow, ← mul_zpow, ← originalPhase_mul D w htwo hw σ τ N]
  exact congrArg Units.val h

theorem originalChainMap_mul (σ τ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) :
    originalChainMap D w htwo hw σ N ≫ originalChainMap D w htwo hw τ N =
      originalChainMap D w htwo hw (σ*τ) N := by
  exact GateACanonicalActionChainLaws.chain_comp
    ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)
    ((actualTower D w htwo hw).q_mem N)
    (originalIntegerAction D w htwo hw σ N).toRingHom
    (originalIntegerAction D w htwo hw τ N).toRingHom
    (originalIntegerAction D w htwo hw (σ*τ) N).toRingHom
    (le_of_eq (originalIntegerAction_ideal D w htwo hw σ N))
    (le_of_eq (originalIntegerAction_ideal D w htwo hw τ N))
    (le_of_eq (originalIntegerAction_ideal D w htwo hw (σ*τ) N))
    (originalPhase D w htwo hw σ N) (originalPhase D w htwo hw τ N)
    (originalPhase D w htwo hw (σ*τ) N)
    (originalPeriod_action D w htwo hw σ N)
    (originalPeriod_action D w htwo hw τ N)
    (originalPeriod_action D w htwo hw (σ*τ) N)
    (coefficient_mul D w htwo hw σ τ N) (phase_power D w htwo hw σ τ N)

theorem originalChainMap_one (N : ℕ+) :
    originalChainMap D w htwo hw 1 N = 𝟙 _ := by
  have hc : (originalIntegerAction D w htwo hw 1 N).toRingHom = RingHom.id _ :=
    congrArg (fun e ↦ e.toRingHom) (originalIntegerAction_one D w htwo hw N)
  have hp : originalPhase D w htwo hw 1 N = 1 :=
    GateAKernels.RadicalAction.zetaUnit_one (originalRadicalSystem D w htwo hw) N.property
  exact (GateACanonicalActionChainLaws.chain_congr
    ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)
    ((actualTower D w htwo hw).q_mem N)
    (originalIntegerAction D w htwo hw 1 N).toRingHom (RingHom.id _)
    (le_of_eq (originalIntegerAction_ideal D w htwo hw 1 N)) (by simp)
    (originalPhase D w htwo hw 1 N) 1
    (originalPeriod_action D w htwo hw 1 N) (by simp) hc hp).trans
      (GateACanonicalActionChainLaws.chain_id
        ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)
        ((actualTower D w htwo hw).q_mem N))

def originalChainIso (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) :
    sourceChain D w htwo hw N ≅ sourceChain D w htwo hw N where
  hom := originalChainMap D w htwo hw σ N
  inv := originalChainMap D w htwo hw σ⁻¹ N
  hom_inv_id := by rw [originalChainMap_mul, mul_inv_cancel, originalChainMap_one]
  inv_hom_id := by rw [originalChainMap_mul, inv_mul_cancel, originalChainMap_one]
end Iut.SourceFaithful.GateACanonicalActionOriginalGroup
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalGroup.originalChainMap_mul
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalGroup.originalChainMap_one
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalGroup.originalChainIso
