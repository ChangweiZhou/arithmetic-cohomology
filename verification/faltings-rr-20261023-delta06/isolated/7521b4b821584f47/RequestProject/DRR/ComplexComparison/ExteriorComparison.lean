module

public import RequestProject.DRR.ComplexComparison.FiniteCone
public import RequestProject.FiniteHermitian.CohomologyDeterminant
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# S6 transport on the actual finite exterior determinant line

The cochain spaces are the scalar extensions of the actual integral terms.
Their frames are the scalar extensions of the given generic-fibre bases.
The proved S6 scalar-extension square is lifted to FiniteHermitian's actual
top-exterior tensor/dual line. A second theorem records the finite acyclic
determinant correction when a cochain norm comparison is transported through
the existing actual kernel/full-cokernel determinant maps. No analytic torsion
or geometric Hodge isometry is asserted.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open scoped TensorProduct
open ArithCoh.SerreLambda ArithCoh.FiniteHermitian

namespace ArithCoh.DRR.ComplexComparison

section Coordinates

variable {V W U Z : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  {n m n' m' : ℕ}

/-- A computed nonzero scalar acts on the actual exterior tensor/dual lines. -/
def coordinateDetTransport (b0 : Module.Basis (Fin n) ℂ V)
    (b1 : Module.Basis (Fin m) ℂ W) (c0 : Module.Basis (Fin n') ℂ U)
    (c1 : Module.Basis (Fin m') ℂ Z) (a : ℂˣ) :
    DetLine n m V W ≃ₗ[ℂ] DetLine n' m' U Z :=
  ((detLineCoordinate b0 b1).trans (LinearEquiv.smulOfUnit a)).trans
    (detLineCoordinate c0 c1).symm

theorem coordinateDetTransport_square (b0 : Module.Basis (Fin n) ℂ V)
    (b1 : Module.Basis (Fin m) ℂ W) (c0 : Module.Basis (Fin n') ℂ U)
    (c1 : Module.Basis (Fin m') ℂ Z) (a : ℂˣ) (x : DetLine n m V W) :
    detLineCoordinate c0 c1 (coordinateDetTransport b0 b1 c0 c1 a x) =
      (a : ℂ) * detLineCoordinate b0 b1 x := by
  simp only [coordinateDetTransport, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  rfl

end Coordinates

section Integral

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [Algebra K ℂ]
  [Algebra R ℂ] [IsScalarTower R K ℂ] [FaithfulSMul R K]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}
  (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
  (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)

/-- The actual complexified integral term, with its proved finite basis. -/
abbrev complexTerm (M : Type*) [AddCommGroup M] [Module R M] :=
  ℂ ⊗[K] (K ⊗[R] M)

def complexTermBasis {M : Type*} [AddCommGroup M] [Module R M]
    (p : IntegralDeterminantData R K M) :
    Module.Basis (Fin p.rank) ℂ (complexTerm (R := R) (K := K) M) :=
  p.basis.baseChange ℂ

/-- The finite differential is scalar extension of the actual integral differential. -/
def complexDifferential {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (d : M →ₗ[R] N) :
    complexTerm (R := R) (K := K) M →ₗ[ℂ] complexTerm (R := R) (K := K) N :=
  (d.baseChange K).baseChange ℂ

/-- No exterior line or term realization is supplied as an equality hypothesis. -/
def integralExteriorCoordinate :
    ℂ ⊗[R] LambdaLine p0.lattice p1.lattice ≃ₗ[ℂ]
      DetLine p0.rank p1.rank (complexTerm (R := R) (K := K) P0)
        (complexTerm (R := R) (K := K) P1) :=
  (extensionCoordinateIso p0.lattice p1.lattice).trans
    (detLineCoordinate (complexTermBasis p0) (complexTermBasis p1)).symm

/-- The finite cone determinant map now acts on actual exterior powers of the terms. -/
def exteriorConeTransport (f : ArithCoh.TwoTermHom dP dQ)
    (hf : ArithCoh.IsQuasiIso f) (s : IntegralConeSection f) :=
  coordinateDetTransport (complexTermBasis p0) (complexTermBasis p1)
    (complexTermBasis q0) (complexTermBasis q1)
    (Units.mk0 (finiteConeScalar p0 p1 q0 q1 f hf s)
      (finiteConeScalar_ne_zero p0 p1 q0 q1 f hf s))

/-- Equality of the complexified S6 map and the finite exterior determinant map. -/
theorem integral_transport_to_exterior (f : ArithCoh.TwoTermHom dP dQ)
    (hf : ArithCoh.IsQuasiIso f) (s : IntegralConeSection f) :
    ((integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s).baseChange R ℂ _ _).trans
        (integralExteriorCoordinate q0 q1) =
      (integralExteriorCoordinate p0 p1).trans
        (exteriorConeTransport p0 p1 q0 q1 f hf s) := by
  apply LinearEquiv.ext
  intro x
  apply (detLineCoordinate (complexTermBasis q0) (complexTermBasis q1)).injective
  simp only [LinearEquiv.trans_apply, integralExteriorCoordinate,
    LinearEquiv.apply_symm_apply]
  rw [exteriorConeTransport, coordinateDetTransport_square]
  simp only [LinearEquiv.apply_symm_apply, Units.val_mk0, finiteConeScalar_eq_embedding]
  exact congrArg (fun g => g x) (extension_transport_square (F := ℂ) p0 p1 q0 q1 f hf s)

end Integral

section FiniteTorsion

variable {V W U Z : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]
  {p q r p' q' r' : ℕ}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [FiniteDimensional ℂ U] [FiniteDimensional ℂ Z] in
theorem coordinateDetTransport_norm
    (eV : OrthonormalBasis (Fin (p + r)) ℂ V)
    (eW : OrthonormalBasis (Fin (q + r)) ℂ W)
    (eU : OrthonormalBasis (Fin (p' + r')) ℂ U)
    (eZ : OrthonormalBasis (Fin (q' + r')) ℂ Z)
    (a : ℂˣ) (x : DetLine (p + r) (q + r) V W) :
    detLineNorm eU eZ (coordinateDetTransport eV.toBasis eW.toBasis
        eU.toBasis eZ.toBasis a x) = ‖(a : ℂ)‖ * detLineNorm eV eW x := by
  unfold detLineNorm
  rw [coordinateDetTransport_square, norm_mul]

/-- Transfer a proved cochain norm ratio through the actual finite cohomology
maps. Both acyclic differential determinants occur, with opposite signs.
The input is a cochain comparison, not a cohomology or Quillen conclusion. -/
theorem cohomology_transport_norm
    (d : V →ₗ[ℂ] W) (d' : U →ₗ[ℂ] Z)
    (eH0 : OrthonormalBasis (Fin p) ℂ (H0 d))
    (eH1 : OrthonormalBasis (Fin q) ℂ (H1 d))
    (eA : OrthonormalBasis (Fin r) ℂ (A d))
    (eB : OrthonormalBasis (Fin r) ℂ (B d))
    (eH0' : OrthonormalBasis (Fin p') ℂ (H0 d'))
    (eH1' : OrthonormalBasis (Fin q') ℂ (H1 d'))
    (eA' : OrthonormalBasis (Fin r') ℂ (A d'))
    (eB' : OrthonormalBasis (Fin r') ℂ (B d'))
    (eV : OrthonormalBasis (Fin (p + r)) ℂ V)
    (eW : OrthonormalBasis (Fin (q + r)) ℂ W)
    (eU : OrthonormalBasis (Fin (p' + r')) ℂ U)
    (eZ : OrthonormalBasis (Fin (q' + r')) ℂ Z)
    (T : DetLine (p + r) (q + r) V W ≃ₗ[ℂ] DetLine (p' + r') (q' + r') U Z)
    (a : ℝ) (hT : ∀ x, detLineNorm eU eZ (T x) = a * detLineNorm eV eW x)
    (y : DetLine p q (H0 d) (W ⧸ LinearMap.range d)) :
    cohomologyDeterminantNorm d' eH0' eH1'
      (cohomologyDeterminantEquiv d' eH0'.toBasis eH1'.toBasis eA'.toBasis eB'.toBasis
        (T ((cohomologyDeterminantEquiv d eH0.toBasis eH1.toBasis
          eA.toBasis eB.toBasis).symm y))) =
      ‖differentialDeterminant eA'.toBasis eB'.toBasis (dA d')‖ * a *
        ‖differentialDeterminant eA.toBasis eB.toBasis (dA d)‖⁻¹ *
        cohomologyDeterminantNorm d eH0 eH1 y := by
  let CP := cohomologyDeterminantEquiv d eH0.toBasis eH1.toBasis eA.toBasis eB.toBasis
  let CQ := cohomologyDeterminantEquiv d' eH0'.toBasis eH1'.toBasis eA'.toBasis eB'.toBasis
  have hQ := cohomologyDeterminantEquiv_inverse_norm d' eH0' eH1' eA' eB' eU eZ
    (CQ (T (CP.symm y)))
  rw [LinearEquiv.symm_apply_apply] at hQ
  have hP := cohomologyDeterminantEquiv_inverse_norm d eH0 eH1 eA eB eV eW y
  change cohomologyDeterminantNorm d' eH0' eH1' (CQ (T (CP.symm y))) = _
  have hn : ‖differentialDeterminant eA'.toBasis eB'.toBasis (dA d')‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (differentialDeterminant_ne_zero _ _ _)
  rw [hT, hP] at hQ
  have hm := congrArg (fun z : ℝ => ‖differentialDeterminant
    eA'.toBasis eB'.toBasis (dA d')‖ * z) hQ
  dsimp only at hm
  simp only [← mul_assoc, mul_inv_cancel₀ hn, one_mul] at hm
  exact hm.symm.trans (by ring)

/-- For the computed coordinate transport no norm comparison is assumed:
the finite cohomology correction is derived from the actual maps. -/
theorem cohomology_coordinate_transport_norm
    (d : V →ₗ[ℂ] W) (d' : U →ₗ[ℂ] Z)
    (eH0 : OrthonormalBasis (Fin p) ℂ (H0 d))
    (eH1 : OrthonormalBasis (Fin q) ℂ (H1 d))
    (eA : OrthonormalBasis (Fin r) ℂ (A d))
    (eB : OrthonormalBasis (Fin r) ℂ (B d))
    (eH0' : OrthonormalBasis (Fin p') ℂ (H0 d'))
    (eH1' : OrthonormalBasis (Fin q') ℂ (H1 d'))
    (eA' : OrthonormalBasis (Fin r') ℂ (A d'))
    (eB' : OrthonormalBasis (Fin r') ℂ (B d'))
    (eV : OrthonormalBasis (Fin (p + r)) ℂ V)
    (eW : OrthonormalBasis (Fin (q + r)) ℂ W)
    (eU : OrthonormalBasis (Fin (p' + r')) ℂ U)
    (eZ : OrthonormalBasis (Fin (q' + r')) ℂ Z)
    (a : ℂˣ) (y : DetLine p q (H0 d) (W ⧸ LinearMap.range d)) :
    cohomologyDeterminantNorm d' eH0' eH1'
      (cohomologyDeterminantEquiv d' eH0'.toBasis eH1'.toBasis eA'.toBasis eB'.toBasis
        (coordinateDetTransport eV.toBasis eW.toBasis eU.toBasis eZ.toBasis a
          ((cohomologyDeterminantEquiv d eH0.toBasis eH1.toBasis
            eA.toBasis eB.toBasis).symm y))) =
      ‖differentialDeterminant eA'.toBasis eB'.toBasis (dA d')‖ * ‖(a : ℂ)‖ *
        ‖differentialDeterminant eA.toBasis eB.toBasis (dA d)‖⁻¹ *
        cohomologyDeterminantNorm d eH0 eH1 y :=
  cohomology_transport_norm d d' eH0 eH1 eA eB eH0' eH1' eA' eB'
    eV eW eU eZ (coordinateDetTransport eV.toBasis eW.toBasis eU.toBasis eZ.toBasis a)
    ‖(a : ℂ)‖ (coordinateDetTransport_norm eV eW eU eZ a) y

end FiniteTorsion

end ArithCoh.DRR.ComplexComparison

