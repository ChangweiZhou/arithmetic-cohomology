import RequestProject.DRR.ComplexComparison.FiniteCone
import RequestProject.Parshin.PrymGramMetricAdapter.CohomologyMetric

/-!
# The finite Hermitian norm of the complexified S6 determinant transport

The four Gram matrices here measure the actual finite model terms in degrees
zero and one, in the frames of the supplied determinant data. The norm ratio
is computed from the finite cone map already identified with scalar extension
of the integral map. This is not an analytic Hodge or Quillen comparison:
transferring a finite model metric to cohomology still requires its actual
acyclic/analytic torsion and frame comparison. The full integral complex and
its quasi-isomorphism have been retained before complex base change.
-/

set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open scoped TensorProduct ComplexOrder
open ArithCoh.SerreLambda ArithCoh.Parshin.PrymGramMetricAdapter

namespace ArithCoh.DRR.ComplexComparison

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [Algebra K ℂ]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}
  (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
  (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)

/-- Unsquared determinant-line map norm in the supplied finite Hermitian term frames. -/
def finiteHermitianNorm (f : ArithCoh.TwoTermHom dP dQ) (hf : ArithCoh.IsQuasiIso f)
    (s : IntegralConeSection f)
    (GP0 : Matrix (Fin p0.rank) (Fin p0.rank) ℂ)
    (GP1 : Matrix (Fin p1.rank) (Fin p1.rank) ℂ)
    (GQ0 : Matrix (Fin q0.rank) (Fin q0.rank) ℂ)
    (GQ1 : Matrix (Fin q1.rank) (Fin q1.rank) ℂ) : ℝ :=
  ‖finiteConeScalar (F := ℂ) p0 p1 q0 q1 f hf s‖ * cohomologyGramNorm GQ0 GQ1 /
    cohomologyGramNorm GP0 GP1

theorem finiteHermitianNorm_pos (f : ArithCoh.TwoTermHom dP dQ) (hf : ArithCoh.IsQuasiIso f)
    (s : IntegralConeSection f)
    {GP0 : Matrix (Fin p0.rank) (Fin p0.rank) ℂ}
    {GP1 : Matrix (Fin p1.rank) (Fin p1.rank) ℂ}
    {GQ0 : Matrix (Fin q0.rank) (Fin q0.rank) ℂ}
    {GQ1 : Matrix (Fin q1.rank) (Fin q1.rank) ℂ}
    (hP0 : GP0.PosDef) (hP1 : GP1.PosDef) (hQ0 : GQ0.PosDef) (hQ1 : GQ1.PosDef) :
    0 < finiteHermitianNorm p0 p1 q0 q1 f hf s GP0 GP1 GQ0 GQ1 :=
  div_pos (mul_pos (norm_pos_iff.mpr (finiteConeScalar_ne_zero p0 p1 q0 q1 f hf s))
    (cohomology_gram_norm_pos hQ0 hQ1)) (cohomology_gram_norm_pos hP0 hP1)

/-- The graded sign is removed only at the norm stage, not from the map identity. -/
theorem finiteConeScalar_norm (f : ArithCoh.TwoTermHom dP dQ) (hf : ArithCoh.IsQuasiIso f)
    (s : IntegralConeSection f) :
    ‖finiteConeScalar (F := ℂ) p0 p1 q0 q1 f hf s‖ =
      ‖(extensionConeMatrix (F := ℂ) p0 p1 q0 q1 f hf s).det‖ := by
  simp only [finiteConeScalar, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Degree-one Gram terms occur with their determinant-dual signs. -/
theorem finiteHermitianNorm_log_formula
    (f : ArithCoh.TwoTermHom dP dQ) (hf : ArithCoh.IsQuasiIso f) (s : IntegralConeSection f)
    {GP0 : Matrix (Fin p0.rank) (Fin p0.rank) ℂ}
    {GP1 : Matrix (Fin p1.rank) (Fin p1.rank) ℂ}
    {GQ0 : Matrix (Fin q0.rank) (Fin q0.rank) ℂ}
    {GQ1 : Matrix (Fin q1.rank) (Fin q1.rank) ℂ}
    (hP0 : GP0.PosDef) (hP1 : GP1.PosDef) (hQ0 : GQ0.PosDef) (hQ1 : GQ1.PosDef) :
    Real.log (finiteHermitianNorm p0 p1 q0 q1 f hf s GP0 GP1 GQ0 GQ1) =
      Real.log ‖(extensionConeMatrix (F := ℂ) p0 p1 q0 q1 f hf s).det‖ +
        (1 / 2 : ℝ) * Real.log GQ0.det.re - (1 / 2 : ℝ) * Real.log GQ1.det.re -
        (1 / 2 : ℝ) * Real.log GP0.det.re + (1 / 2 : ℝ) * Real.log GP1.det.re := by
  have hc := norm_ne_zero_iff.mpr (finiteConeScalar_ne_zero (F := ℂ) p0 p1 q0 q1 f hf s)
  have hP := (cohomology_gram_norm_pos hP0 hP1).ne'
  have hQ := (cohomology_gram_norm_pos hQ0 hQ1).ne'
  unfold finiteHermitianNorm
  rw [Real.log_div (mul_ne_zero hc hQ) hP, Real.log_mul hc hQ, finiteConeScalar_norm]
  change _ + cohomologyGramLog GQ0 GQ1 - cohomologyGramLog GP0 GP1 = _
  rw [cohomology_gram_log_formula hQ0 hQ1, cohomology_gram_log_formula hP0 hP1]
  ring

/-- The computed ratio compares the norms of every vector under the actual finite map. -/
theorem finiteHermitianNorm_apply
    (f : ArithCoh.TwoTermHom dP dQ) (hf : ArithCoh.IsQuasiIso f) (s : IntegralConeSection f)
    {GP0 : Matrix (Fin p0.rank) (Fin p0.rank) ℂ}
    {GP1 : Matrix (Fin p1.rank) (Fin p1.rank) ℂ}
    (GQ0 : Matrix (Fin q0.rank) (Fin q0.rank) ℂ)
    (GQ1 : Matrix (Fin q1.rank) (Fin q1.rank) ℂ)
    (hP0 : GP0.PosDef) (hP1 : GP1.PosDef) (z : ℂ) :
    ‖finiteConeDetEquiv p0 p1 q0 q1 f hf s z‖ * cohomologyGramNorm GQ0 GQ1 =
      finiteHermitianNorm p0 p1 q0 q1 f hf s GP0 GP1 GQ0 GQ1 *
        (‖z‖ * cohomologyGramNorm GP0 GP1) := by
  rw [finiteConeDetEquiv_apply, norm_mul]
  unfold finiteHermitianNorm
  field_simp [(cohomology_gram_norm_pos hP0 hP1).ne']

variable [Algebra R ℂ] [IsScalarTower R K ℂ] [FaithfulSMul R K]

/-- The same Hermitian norm ratio applies directly to the complexified integral map. -/
theorem integral_transport_hermitian_norm
    (f : ArithCoh.TwoTermHom dP dQ) (hf : ArithCoh.IsQuasiIso f) (s : IntegralConeSection f)
    {GP0 : Matrix (Fin p0.rank) (Fin p0.rank) ℂ}
    {GP1 : Matrix (Fin p1.rank) (Fin p1.rank) ℂ}
    (GQ0 : Matrix (Fin q0.rank) (Fin q0.rank) ℂ)
    (GQ1 : Matrix (Fin q1.rank) (Fin q1.rank) ℂ)
    (hP0 : GP0.PosDef) (hP1 : GP1.PosDef)
    (x : ℂ ⊗[R] LambdaLine p0.lattice p1.lattice) :
    ‖extensionCoordinate q0.lattice q1.lattice
        (((integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s).toLinearMap.baseChange ℂ) x)‖ *
      cohomologyGramNorm GQ0 GQ1 =
      finiteHermitianNorm p0 p1 q0 q1 f hf s GP0 GP1 GQ0 GQ1 *
        (‖extensionCoordinate p0.lattice p1.lattice x‖ * cohomologyGramNorm GP0 GP1) := by
  have h := congrArg (fun g => g x) (extension_transport_square (F := ℂ) p0 p1 q0 q1 f hf s)
  have hc : extensionCoordinate q0.lattice q1.lattice
      (((integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s).toLinearMap.baseChange ℂ) x) =
      finiteConeDetEquiv p0 p1 q0 q1 f hf s (extensionCoordinate p0.lattice p1.lattice x) := by
    simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, finiteConeDetEquiv_apply,
      finiteConeScalar_eq_embedding] using h
  rw [hc]
  exact finiteHermitianNorm_apply p0 p1 q0 q1 f hf s GQ0 GQ1 hP0 hP1 _

end ArithCoh.DRR.ComplexComparison
