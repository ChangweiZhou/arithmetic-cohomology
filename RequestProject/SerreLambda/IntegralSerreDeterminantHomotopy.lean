module

public import RequestProject.SerreLambda.IntegralDualDeterminant
public import RequestProject.SerreLambda.IntegralDeterminantComposition

/-! Homotopy independence of the direct Serre determinant assembly, proved
with small generic module variables before any geometric specialization. -/

@[expose] public section
noncomputable section
namespace ArithCoh.SerreLambda

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [Module.Finite R P0] [Module.Projective R P0]
  [Module.Finite R P1] [Module.Projective R P1] [Module.Projective R Q1]
  {dQ : Q0 →ₗ[R] Q1}

/-- Equal actual homotopy classes give equal integral line maps after the
same normalized reversed-dual adapter. -/
theorem integralSerreDeterminant_homotopy
    (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
    (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)
    (dP : P0 →ₗ[R] P1) (u v : TwoTermHom (DRR.dualD dP) dQ)
    (hu : IsQuasiIso u) (hv : IsQuasiIso v) (H : TwoTermHomotopy u v) :
    (integralDualDeterminant p0 p1 dP).trans
      (twoTermDetTransport p1.dual p0.dual q0 q1 u hu) =
        (integralDualDeterminant p0 p1 dP).trans
          (twoTermDetTransport p1.dual p0.dual q0 q1 v hv) :=
  congrArg
    (fun t : LambdaLine p1.dual.lattice p0.dual.lattice ≃ₗ[R]
        LambdaLine q0.lattice q1.lattice =>
      (integralDualDeterminant p0 p1 dP).trans t)
    (twoTermDetTransport_homotopy p1.dual p0.dual q0 q1 H hu hv).symm

end ArithCoh.SerreLambda
