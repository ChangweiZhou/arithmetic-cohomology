module

public import RequestProject.SerreLambda.IntegralDualNaturality

/-! Inverting a proved trace square gives the corresponding square for the
actual inverse maps. This helper is used only after the geometric trace
homotopy is constructed; it is not a geometric naturality assumption. -/

@[expose] public section
noncomputable section
namespace ArithCoh.SerreLambda
variable {R : Type} [CommRing R]
  {A0 A1 B0 B1 Q0 Q1 T0 T1 : Type}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup T0] [Module R T0] [AddCommGroup T1] [Module R T1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1}
  {dQ : Q0 →ₗ[R] Q1} {dT : T0 →ₗ[R] T1}

/-- The inverse square follows from the actual trace square and the actual
two inverse homotopies, without choosing new inverse coordinates. -/
theorem twoTermSerreInverse_naturality
    [Module.Projective R B0] [Module.Projective R B1]
    (tA : TwoTermHom dQ dA) (tB : TwoTermHom dT dB)
    (uA : TwoTermHom dA dQ) (uB : TwoTermHom dB dT)
    (a : TwoTermHom dB dA) (b : TwoTermHom dT dQ)
    (htA : IsQuasiIso tA)
    (HuA : TwoTermHomotopy (tA.comp uA) (TwoTermHom.id dA))
    (HuB : TwoTermHomotopy (tB.comp uB) (TwoTermHom.id dB))
    (H : TwoTermHomotopy (tA.comp b) (a.comp tB)) :
    Nonempty (TwoTermHomotopy (b.comp uB) (uA.comp a)) := by
  apply homotopy_of_comp_homotopy htA
  exact (H.compRight (e := uB)).trans
    ((HuB.compLeft (e := a)).trans (HuA.compRight (e := a)).symm)

end ArithCoh.SerreLambda
