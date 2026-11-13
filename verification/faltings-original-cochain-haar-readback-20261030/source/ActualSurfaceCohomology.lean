import ReadbackTorsionFinite
import Mathlib.Algebra.Module.Torsion.Basic
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.SheafCoh
namespace ArithCoh.Faltings.ActualRR
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
/-- Literal original H0, via the actual finite-model quasi-isomorphism. -/
def actualSurfaceH0Original : integralH0 (actualSurfaceDifferential C L hL) ≃ₗ[𝓞 K]
    HR (baseHom C.f) L 0 := by
  dsimp only [actualSurfaceDifferential]
  exact (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).H0_equiv.trans
    (commonCechTruncationH0 C.toProjectiveFlatRelativeCurve L)
/-- Literal FULL original H1, including torsion. -/
def actualSurfaceH1Original : integralH1 (actualSurfaceDifferential C L hL) ≃ₗ[𝓞 K]
    HR (baseHom C.f) L 1 := by
  dsimp only [actualSurfaceDifferential]
  exact (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).H1_equiv.trans
    (commonCechTruncationH1 C.toProjectiveFlatRelativeCurve L hL)
/-- The finite original P1 produces finiteness of its full H1 torsion. -/
def actualSurfaceH1FiniteModule : Module.Finite (𝓞 K)
    (integralH1 (actualSurfaceDifferential C L hL)) := inferInstance
/-- H1 torsion finiteness is produced,not supplied by the Haar consumer. -/
theorem actualSurfaceH1Torsion_finite :
    Finite (integralH1Torsion (actualSurfaceDifferential C L hL)) := by
  letI := actualSurfaceH1FiniteModule C L hL
  exact numberRingTorsion_finite (K := K) (integralH1 (actualSurfaceDifferential C L hL))
end ArithCoh.Faltings.ActualRR
