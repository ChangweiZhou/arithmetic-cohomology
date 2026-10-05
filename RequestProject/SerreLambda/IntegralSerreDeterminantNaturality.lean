module

public import RequestProject.SerreLambda.IntegralDualDeterminantCoherence
public import RequestProject.SerreLambda.IntegralDeterminantComposition

/-! Determinant naturality for a proved actual Serre inverse square. The
negative-dual determinant square and ordinary transport composition are the
accepted integral maps, with their original differential-rank correction. -/

@[expose] public section
noncomputable section
namespace ArithCoh.SerreLambda
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {P0 P1 P0' P1' Q0 Q1 Q0' Q1' : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup P0'] [Module R P0'] [AddCommGroup P1'] [Module R P1']
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup Q0'] [Module R Q0'] [AddCommGroup Q1'] [Module R Q1']
  [Module.Finite R P0] [Module.Projective R P0]
  [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R P0'] [Module.Projective R P0']
  [Module.Finite R P1'] [Module.Projective R P1']
  [Module.Projective R Q1] [Module.Projective R Q1']
  {dP : P0 →ₗ[R] P1} {dP' : P0' →ₗ[R] P1'}
  {dQ : Q0 →ₗ[R] Q1} {dQ' : Q0' →ₗ[R] Q1'}

/-- The original source determinant map, actual Serre map, and independent
contravariant target determinant map commute once the genuine inverse
homotopy square has been proved geometrically. -/
theorem integralSerreDeterminant_naturality
    (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
    (p0' : IntegralDeterminantData R K P0') (p1' : IntegralDeterminantData R K P1')
    (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)
    (q0' : IntegralDeterminantData R K Q0') (q1' : IntegralDeterminantData R K Q1')
    (f : TwoTermHom dP dP') (g : TwoTermHom dQ' dQ)
    (u : TwoTermHom (DRR.dualD dP) dQ) (u' : TwoTermHom (DRR.dualD dP') dQ')
    (hf : IsQuasiIso f) (hg : IsQuasiIso g) (hu : IsQuasiIso u) (hu' : IsQuasiIso u')
    (H : TwoTermHomotopy (g.comp u') (u.comp (dualHom f))) :
    ((twoTermDetTransport p0 p1 p0' p1' f hf).trans
      ((integralDualDeterminant p0' p1' dP').trans
        (twoTermDetTransport p1'.dual p0'.dual q0' q1' u' hu'))).trans
          (twoTermDetTransport q0' q1' q0 q1 g hg) =
      (integralDualDeterminant p0 p1 dP).trans
        (twoTermDetTransport p1.dual p0.dual q0 q1 u hu) := by
  let hb := dualHom_isQuasiIso f hf
  have hc := (twoTermDetTransport_homotopy p1'.dual p0'.dual q0 q1 H
    (hg.comp hu') (hu.comp hb)).symm
  rw [twoTermDetTransport_comp p1'.dual p0'.dual q0' q1' q0 q1 u' g hu' hg,
    twoTermDetTransport_comp p1'.dual p0'.dual p1.dual p0.dual q0 q1
      (dualHom f) u hb hu] at hc
  have hd := integralDualDeterminant_naturality p0 p1 p0' p1' f hf
  apply LinearEquiv.ext
  intro x
  have hdX := congrArg (fun e => e x) hd
  have hcX := congrArg (fun e => e
    ((twoTermDetTransport p1'.dual p0'.dual p1.dual p0.dual (dualHom f) hb).symm
      (integralDualDeterminant p0 p1 dP x))) hc
  simp only [LinearEquiv.trans_apply] at hdX hcX ⊢
  rw [hdX]
  simpa only [LinearEquiv.apply_symm_apply] using hcX

end ArithCoh.SerreLambda
