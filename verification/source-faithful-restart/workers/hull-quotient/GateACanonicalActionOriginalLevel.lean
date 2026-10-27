import GateACanonicalActionOriginalPhase
/-! SOURCE ONLY. Identify the remote generic inclusions with the literal
actualTower maps, then consume its equivariance/phase-power formulas. -/
noncomputable section
universe u
namespace Iut.SourceFaithful.GateACanonicalActionOriginalLevel
open GateASourceConstTower.Actual ActualNativeTateBase GateACanonicalActionOriginalInputs
  GateACanonicalActionOriginalAdapter GateACanonicalActionOriginalPhase
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

theorem originalInclusion_eq (N M : ℕ+) (h : (N : ℕ) ∣ M) :
    (actualTower D w htwo hw).φ N M h =
      (GateAKernels.RadicalAction.incO (K := Kw D w)
        (originalRadicalSystem D w htwo hw) M.property h).toRingHom := by
  ext x
  apply Subtype.ext
  apply Subtype.ext
  rfl

theorem originalInclusion_action (N M : ℕ+) (h : (N : ℕ) ∣ M)
    (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (x : (actualTower D w htwo hw).R N) :
    (actualTower D w htwo hw).φ N M h (originalIntegerAction D w htwo hw σ N x) =
      originalIntegerAction D w htwo hw σ M ((actualTower D w htwo hw).φ N M h x) := by
  rw [originalInclusion_eq]
  exact GateAKernels.RadicalAction.incO_restrictO
    (originalRadicalSystem D w htwo hw) M.property h σ x

/-- All-level compatibility retains the actual quotient M/N. -/
theorem originalInclusion_phase (N M : ℕ+) (h : (N : ℕ) ∣ M)
    (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) :
    Units.map ((actualTower D w htwo hw).φ N M h).toMonoidHom
      (originalPhase D w htwo hw σ N) =
        originalPhase D w htwo hw σ M ^ ((M : ℕ)/(N : ℕ)) := by
  rw [originalInclusion_eq]
  exact GateAKernels.RadicalAction.incO_zetaUnit
    (originalRadicalSystem D w htwo hw) N.property M.property h σ
end Iut.SourceFaithful.GateACanonicalActionOriginalLevel
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalLevel.originalInclusion_eq
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalLevel.originalInclusion_action
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalLevel.originalInclusion_phase
