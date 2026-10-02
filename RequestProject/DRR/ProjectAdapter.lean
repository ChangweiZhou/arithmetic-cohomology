module

public import RequestProject.DRR.ReversedDual
public import RequestProject.BaseLinear.ProjectiveModel

/-!
# Thin adapters to the accepted two-term and finite-projective-model APIs

All statements are equations in `Pic R`. The duality endpoint consumes a supplied actual
chain map and the project's existing quasi-isomorphism proof. No geometric duality theorem
or canonical determinant-line isomorphism is asserted.
-/

@[expose] public section

namespace ArithCoh.DRR

section Adapter

variable {R : Type*} [CommRing R]
  {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- **A1.** The existing project's bijective kernel/cokernel maps imply all four
elementwise conditions of the determinant API. -/
theorem projectIsQuasiIso_to_DRR (f : ArithCoh.TwoTermHom dP dQ)
    (hf : ArithCoh.IsQuasiIso f) : IsTwoTermQuasiIso dP dQ f.f0 f.f1 where
  comm p := (f.comm_apply p).symm
  inj0 p hp hfp := by
    have h : f.H0map ⟨p, hp⟩ = f.H0map 0 := by
      apply Subtype.ext
      simpa using hfp
    exact congrArg Subtype.val (hf.1.1 h)
  surj0 q hq := by
    obtain ⟨p, hp⟩ := hf.1.2 ⟨q, hq⟩
    exact ⟨p, p.2, congrArg Subtype.val hp⟩
  inj1 x hx := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply hf.2.1
    simpa only [TwoTermHom.H1map_mk, map_zero] using
      (Submodule.Quotient.mk_eq_zero _).mpr hx
  surj1 z := by
    obtain ⟨y, hy⟩ := hf.2.2 (Submodule.Quotient.mk z)
    obtain ⟨x, rfl⟩ := (LinearMap.range dP).mkQ_surjective y
    refine ⟨x, ?_⟩
    apply (Submodule.Quotient.eq (LinearMap.range dQ)).mp
    exact hy.symm

end Adapter

universe u

section Models

variable {R : Type u} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {δ : C0 →ₗ[R] C1}

/-- Class-level determinant of an accepted finite projective model. -/
noncomputable def modelLambdaClass (M : ArithCoh.FiniteProjectiveModel R δ) : CommRing.Pic R :=
  lambdaClass K M.d

/-- **A2.** Model independence uses the existing S4 comparison and the thin adapter. -/
theorem modelLambdaClass_eq (M M' : ArithCoh.FiniteProjectiveModel R δ) :
    modelLambdaClass K M = modelLambdaClass K M' :=
  lambdaClass_eq_of_qiso (projectIsQuasiIso_to_DRR (ArithCoh.projectiveModel_comparison M M')
    (ArithCoh.projectiveModel_comparison_isQuasiIso M M'))

/-- The model class is its kernel determinant times its inverse cokernel determinant. -/
theorem modelLambdaClass_eq_modelCohomology (M : ArithCoh.FiniteProjectiveModel R δ) :
    modelLambdaClass K M = modDet K (ArithCoh.TwoTermH0 M.d) *
      (modDet K (ArithCoh.TwoTermH1 M.d))⁻¹ :=
  lambdaClass_eq_modDet K M.d

/-- Compatibility with S4's actual `H0_equiv` and `H1_equiv`, retaining all cokernel torsion. -/
theorem modelLambdaClass_eq_cohomology [Module.Finite R (ArithCoh.TwoTermH0 δ)]
    [Module.Finite R (ArithCoh.TwoTermH1 δ)] (M : ArithCoh.FiniteProjectiveModel R δ) :
    modelLambdaClass K M = modDet K (ArithCoh.TwoTermH0 δ) *
      (modDet K (ArithCoh.TwoTermH1 δ))⁻¹ := by
  rw [modelLambdaClass_eq_modelCohomology,
    modDet_congr K M.H0_equiv, modDet_congr K M.H1_equiv]

end Models

section Duality

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [Module.Finite R P0] [Module.Projective R P0]
  [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0]
  [Module.Finite R Q1] [Module.Projective R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- **Conditional SERRE-λ-class.** An explicit quasi-isomorphism from the ordinary reversed
dual to `Q` implies equality of determinant classes. In standard cohomological indexing the
source is `RHom(P,R)[-1]`. This theorem supplies no geometric quasi-isomorphism. -/
theorem lambdaClass_eq_of_duality_qiso
    (u : ArithCoh.TwoTermHom (dualD dP) dQ) (hu : ArithCoh.IsQuasiIso u) :
    lambdaClass K dQ = lambdaClass K dP :=
  (lambdaClass_eq_of_qiso (projectIsQuasiIso_to_DRR u hu)).symm.trans (lambdaClass_dual dP)

end Duality

section ModelDuality

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {C0 C1 D0 D1 : Type u} [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1] [AddCommGroup D0] [Module R D0]
  [AddCommGroup D1] [Module R D1]
  {δ : C0 →ₗ[R] C1} {ε : D0 →ₗ[R] D1}

/-- The same conditional Picard-class endpoint for accepted finite projective models. -/
theorem modelLambdaClass_serre (M : ArithCoh.FiniteProjectiveModel R δ)
    (N : ArithCoh.FiniteProjectiveModel R ε)
    (u : ArithCoh.TwoTermHom (dualD M.d) N.d) (hu : ArithCoh.IsQuasiIso u) :
    modelLambdaClass K N = modelLambdaClass K M :=
  lambdaClass_eq_of_duality_qiso u hu

end ModelDuality

end ArithCoh.DRR
