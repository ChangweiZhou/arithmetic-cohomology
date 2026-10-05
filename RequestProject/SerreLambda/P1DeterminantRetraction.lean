module

public import RequestProject.SerreLambda.IntegralDeterminantComposition

/-! Cancellation of the actual normalized integral determinant transports
along a two-term homotopy retraction. All maps and homotopies remain explicit;
no equality of determinant transports is assumed. -/

@[expose] public section
noncomputable section

namespace ArithCoh.SerreLambda
open DRR

section TwoTerm
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [Module.Projective R P1] [Module.Projective R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- A genuine two-term retraction and an actual homotopy of the return
maps give cancellation of the original integral determinant-line maps. -/
theorem p1TwoTermDetTransport_retraction
    (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
    (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)
    (i : TwoTermHom dP dQ) (t g : TwoTermHom dQ dP)
    (hi : IsQuasiIso i) (ht : IsQuasiIso t) (hg : IsQuasiIso g)
    (Hti : TwoTermHomotopy (t.comp i) (TwoTermHom.id dP))
    (Htg : TwoTermHomotopy t g) :
    (twoTermDetTransport p0 p1 q0 q1 i hi).trans
      (twoTermDetTransport q0 q1 p0 p1 g hg) =
      LinearEquiv.refl R (LambdaLine p0.lattice p1.lattice) := by
  have htg := twoTermDetTransport_homotopy q0 q1 p0 p1 Htg ht hg
  have hti := twoTermDetTransport_homotopy p0 p1 p0 p1 Hti
    (ht.comp hi) (isQuasiIso_id dP)
  exact (congrArg
    (fun e : LambdaLine q0.lattice q1.lattice ≃ₗ[R] LambdaLine p0.lattice p1.lattice =>
      (twoTermDetTransport p0 p1 q0 q1 i hi).trans e) htg).trans
    ((twoTermDetTransport_comp p0 p1 q0 q1 p0 p1 i t hi ht).symm.trans
      (hti.symm.trans (twoTermDetTransport_id p0 p1 dP)))

end TwoTerm

/-- Cancellation of an actual linear equivalence retraction, at the level
of maps rather than isomorphism classes. -/
theorem p1LinearEquiv_eq_symm_of_retraction
    {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A ≃ₗ[R] B) (r : B ≃ₗ[R] A)
    (h : e.trans r = LinearEquiv.refl R A) : e = r.symm := by
  apply LinearEquiv.ext
  intro x
  apply r.injective
  exact (congrArg (fun f : A ≃ₗ[R] A => f x) h).trans
    (r.apply_symm_apply x).symm

/-- Cancel a common actual coordinate equivalence from a factorized trace
square, keeping every composition abstract until its final evaluation. -/
theorem p1LinearEquiv_trace_factor_cancel
    {R X Y Z U V W : Type*} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (S : X ≃ₗ[R] Y) (b : Y ≃ₗ[R] Z) (t : Z ≃ₗ[R] U)
    (a : X ≃ₗ[R] V) (d : V ≃ₗ[R] U) (r : U ≃ₗ[R] W)
    (c : Y ≃ₗ[R] W) (v : X ≃ₗ[R] W)
    (hs : (b.trans t).trans r = c)
    (hc : S.trans c = v)
    (hd : (a.trans d).trans r = v) :
    (S.trans b).trans t = a.trans d := by
  apply LinearEquiv.ext
  intro x
  apply r.injective
  exact (congrArg (fun f : Y ≃ₗ[R] W => f (S x)) hs).trans
    ((congrArg (fun f : X ≃ₗ[R] W => f x) hc).trans
      (congrArg (fun f : X ≃ₗ[R] W => f x) hd).symm)

end ArithCoh.SerreLambda
