module

public import RequestProject.SerreLambda.IntegralDualNaturality

/-! A small homotopy calculation for transporting an actual inverse.
All hypotheses are genuine chain homotopies, not determinant conclusions. -/

@[expose] public section
noncomputable section
namespace ArithCoh.SerreLambda
variable {R : Type} [CommRing R]
  {A0 A1 B0 B1 Q0 Q1 N0 N1 : Type}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup N0] [Module R N0] [AddCommGroup N1] [Module R N1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1}
  {dQ : Q0 →ₗ[R] Q1} {dN : N0 →ₗ[R] N1}

/-- If the trace is compared by an actual homotopy and the two comparison
cycles are homotopic to identity, the transported inverse is a right inverse. -/
def twoTermInverseTransportHomotopy
    (t : TwoTermHom dQ dA) (u : TwoTermHom dA dQ)
    (a : TwoTermHom dA dB) (b : TwoTermHom dB dA)
    (c : TwoTermHom dN dQ) (d : TwoTermHom dQ dN)
    (v : TwoTermHom dN dB)
    (Ht : TwoTermHomotopy (t.comp u) (TwoTermHom.id dA))
    (Hab : TwoTermHomotopy (a.comp b) (TwoTermHom.id dB))
    (Hcd : TwoTermHomotopy (c.comp d) (TwoTermHom.id dQ))
    (Hv : TwoTermHomotopy v (a.comp (t.comp c))) :
    TwoTermHomotopy (v.comp (d.comp (u.comp b))) (TwoTermHom.id dB) := by
  have H1 := Hv.compRight (e := d.comp (u.comp b))
  have H2 := (Hcd.compRight (e := u.comp b)).compLeft (e := a.comp t)
  have H3 := (Ht.compRight (e := b)).compLeft (e := a)
  exact H1.trans (H2.trans (H3.trans Hab))

end ArithCoh.SerreLambda
