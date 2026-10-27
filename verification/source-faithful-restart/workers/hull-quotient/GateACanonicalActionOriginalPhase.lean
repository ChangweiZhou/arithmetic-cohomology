import GateACanonicalActionOriginalAdapter
/-! SOURCE ONLY. Forced phase of the SAME original source action, to be consumed
by the generic completed-node action constructor. No source line lift assumed. -/
noncomputable section
universe u
namespace Iut.SourceFaithful.GateACanonicalActionOriginalPhase
open GateASourceConstants GateASourceConstTower.Actual ActualNativeTateBase ActualOriginalTateChain
open GateACanonicalActionOriginalInputs GateACanonicalActionOriginalAdapter
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

def originalPhase (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) :
    ((actualTower D w htwo hw).R N)ˣ :=
  GateAKernels.RadicalAction.zetaUnit
    (originalRadicalSystem D w htwo hw) N.property σ

theorem originalPhase_pow (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) :
    originalPhase D w htwo hw σ N ^ (N : ℕ) = 1 :=
  GateAKernels.RadicalAction.zetaUnit_pow
    (originalRadicalSystem D w htwo hw) N.property σ

theorem originalPhase_mul (σ τ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) :
    originalPhase D w htwo hw (σ*τ) N =
      Units.map (originalIntegerAction D w htwo hw σ N).toMonoidHom
        (originalPhase D w htwo hw τ N) * originalPhase D w htwo hw σ N :=
  GateAKernels.RadicalAction.zetaUnit_mul
    (originalRadicalSystem D w htwo hw) N.property σ τ

/-- Exact original node-parameter scaling; neither native roots nor a chosen
scalar action is substituted into the actual source period. -/
theorem originalPeriod_action (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) :
    originalIntegerAction D w htwo hw σ N ((actualTower D w htwo hw).q N) =
      (originalPhase D w htwo hw σ N : (actualTower D w htwo hw).R N) *
        (actualTower D w htwo hw).q N := by
  apply Subtype.ext
  apply Subtype.ext
  exact GateAKernels.RadicalAction.aut_r_eq
    (originalRadicalSystem D w htwo hw) σ N.property
end Iut.SourceFaithful.GateACanonicalActionOriginalPhase
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalPhase.originalPhase
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalPhase.originalPhase_pow
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalPhase.originalPhase_mul
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalPhase.originalPeriod_action
