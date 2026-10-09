module

public import RequestProject.DRR.AcyclicTermTransport

/-! The actual degree-zero cone transport in arbitrary independently supplied
integral generic frames. The scalar records the genuine frame change. -/

@[expose] public section
noncomputable section
universe u v
set_option maxHeartbeats 800000

namespace ArithCoh.DRR.AcyclicModel
open SerreLambda InsertionMaps

variable {R : Type u} {K : Type v} [CommRing R] [Field K] [Algebra R K]
  [FaithfulSMul R K]
  {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  (e : A ≃ₗ[R] B) (a : IntegralDeterminantData R K A) (b : IntegralDeterminantData R K B)

include e in
/-- Equality of the generic ranks follows from the actual integral equivalence. -/
theorem degreeZeroRank : a.rank = b.rank := by
  have h := Fintype.card_congr (a.basis.indexEquiv
    (b.basis.map (baseChangeEquiv (K := K) e.symm)))
  simpa using h

/-- The actual cone scalar is the actual arbitrary-frame determinant of the term map. -/
theorem degreeZeroConeScalar_frames :
    integralConeScalar a (zeroDeterminantData (R := R) (K := K))
      b (zeroDeterminantData (R := R) (K := K))
      (termIsoHom (dP := (0 : A →ₗ[R] PUnit.{u + 1}))
        (dQ := (0 : B →ₗ[R] PUnit.{u + 1})) e (LinearEquiv.refl R _) (by simp))
      (termIsoHom_isQuasiIso e (LinearEquiv.refl R _) (by simp))
      (termIsoConeSection e (LinearEquiv.refl R _) (by simp)) =
    determinantScalar (a.basis.reindex (finCongr (degreeZeroRank e a b))) b.basis
      (baseChangeEquiv (K := K) e) := by
  unfold integralConeScalar
  rw [degreeZeroCone,genericProdEquiv_degreeZero]
  rw [determinantScalar_fin_prod a.basis
    (zeroDeterminantData (R := R) (K := K)).basis b.basis
    (zeroDeterminantData (R := R) (K := K)).basis (degreeZeroRank e a b) rfl]
  simp only [finCongr_refl,Module.Basis.reindex_refl,determinantScalar_refl,mul_one]

/-- The original normalized transport retains this frame-change scalar. -/
theorem degreeZeroTransport_coordinate_frames
    (x : LambdaLine a.lattice (zeroDeterminantData (R := R) (K := K)).lattice) :
    (concentratedLambdaEquiv b.lattice
      (twoTermDetTransport a (zeroDeterminantData (R := R) (K := K))
        b (zeroDeterminantData (R := R) (K := K))
        (termIsoHom (dP := (0 : A →ₗ[R] PUnit.{u + 1}))
          (dQ := (0 : B →ₗ[R] PUnit.{u + 1})) e (LinearEquiv.refl R _) (by simp))
        (termIsoHom_isQuasiIso e (LinearEquiv.refl R _) (by simp)) x) : K) =
    determinantScalar (a.basis.reindex (finCongr (degreeZeroRank e a b))) b.basis
      (baseChangeEquiv (K := K) e) * (concentratedLambdaEquiv a.lattice x : K) := by
  change (lambdaLatticeEquiv b.lattice (zeroDeterminantData (R := R) (K := K)).lattice
    (twoTermDetTransport a (zeroDeterminantData (R := R) (K := K))
      b (zeroDeterminantData (R := R) (K := K))
      (termIsoHom (dP := (0 : A →ₗ[R] PUnit.{u + 1}))
        (dQ := (0 : B →ₗ[R] PUnit.{u + 1})) e (LinearEquiv.refl R _) (by simp))
      (termIsoHom_isQuasiIso e (LinearEquiv.refl R _) (by simp)) x) : K) = _
  rw [ExtensionModel.KernelComparison.transport_coordinate _ _ _ _ _ _
    (termIsoConeSection e (LinearEquiv.refl R _) (by simp)),degreeZeroConeScalar_frames]
  simp only [zeroDeterminantData,zero_mul,pow_zero,one_mul]
  rfl

end ArithCoh.DRR.AcyclicModel
