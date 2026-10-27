import GateACanonicalActionOriginalPhase
import GateACanonicalActionTauPolynomial
/-! Source draft. Forced local frame factors for the SAME original coefficient
and node action. These are necessary local inputs for a section-preserving lift
on the quadratic line; no global lift, inherited cover action, or E is claimed. -/
noncomputable section
universe u
namespace Iut.SourceFaithful.GateACanonicalActionOriginalLineFactors
open GateASourceConstTower.Actual GateACanonicalActionOriginalAdapter
  GateACanonicalActionOriginalPhase ActualNativeTateBase
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- The frame factor is forced by preserving the original quadratic section,
not chosen independently of the original period action. -/
def tauFrameFactor (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ) :
    ((actualTower D w htwo hw).R N)ˣ :=
  originalPhase D w htwo hw σ N ^ (i^2-i-1)

/-- Exact adjacent frame compatibility, retaining the quadratic transition T². -/
theorem tauFrameFactor_adjacent
    (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ) :
    tauFrameFactor D w htwo hw σ N (i+1) =
      originalPhase D w htwo hw σ N ^ (2*i) * tauFrameFactor D w htwo hw σ N i :=
  GateACanonicalActionTauPolynomial.adjacent_multiplier _ i

/-- The derived local factors obey the original semilinear composition law. -/
theorem tauFrameFactor_mul
    (σ τ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ) :
    tauFrameFactor D w htwo hw (σ*τ) N i =
      Units.map (originalIntegerAction D w htwo hw σ N).toMonoidHom
        (tauFrameFactor D w htwo hw τ N i) * tauFrameFactor D w htwo hw σ N i := by
  unfold tauFrameFactor
  rw [originalPhase_mul, mul_zpow]
  simp only [map_zpow]

/-- Preservation is the actual polynomial equation with the literal original
coefficient automorphism and its forced phase. It is not a supplied lift law. -/
theorem tauFrameFactor_preserves
    (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ) :
    MvPolynomial.C (tauFrameFactor D w htwo hw σ N i : (actualTower D w htwo hw).R N) *
      GateACanonicalActionTauPolynomial.substitution
        (originalIntegerAction D w htwo hw σ N).toRingHom
        (originalPhase D w htwo hw σ N) i
        (GateACanonicalActionTauPolynomial.tauPolynomial ((actualTower D w htwo hw).q N) i) =
      GateACanonicalActionTauPolynomial.tauPolynomial ((actualTower D w htwo hw).q N) i :=
  GateACanonicalActionTauPolynomial.tau_preserving_multiplier _ _ _ _
    (originalPeriod_action D w htwo hw σ N) i
end Iut.SourceFaithful.GateACanonicalActionOriginalLineFactors
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalLineFactors.tauFrameFactor
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalLineFactors.tauFrameFactor_adjacent
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalLineFactors.tauFrameFactor_mul
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalLineFactors.tauFrameFactor_preserves
