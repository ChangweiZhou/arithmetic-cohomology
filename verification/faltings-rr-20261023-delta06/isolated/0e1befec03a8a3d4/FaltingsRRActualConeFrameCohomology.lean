import FaltingsRRActualConeFrames

/-! PRIVATE SOURCE ASSEMBLY. Use the original cochain frames in
the normalized cone/cohomology square. Only basis-coordinate cancellation
is performed; the actual cohomology arrows and full cokernels remain fixed. -/
noncomputable section
set_option autoImplicit false
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem originalOrderedBasis_map
    {V W V' W' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W'] [Module ℂ W'] {m n : ℕ}
    (b : Module.Basis (Fin m) ℂ V) (c : Module.Basis (Fin n) ℂ W)
    (e : V ≃ₗ[ℂ] V') (e' : W ≃ₗ[ℂ] W') :
    orderedSumBasis (b.map e) (c.map e') =
      (orderedSumBasis b c).map (e.prodCongr e') := by
  apply Module.Basis.eq_of_apply_eq
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [orderedSumBasis_castAdd, Module.Basis.map_apply,
      LinearEquiv.prodCongr_apply, map_zero]
  · simp only [orderedSumBasis_natAdd, Module.Basis.map_apply,
      LinearEquiv.prodCongr_apply, map_zero]

variable {P0 P1 Q0 Q1 : Type*}
  [NormedAddCommGroup P0] [InnerProductSpace ℂ P0] [FiniteDimensional ℂ P0]
  [NormedAddCommGroup P1] [InnerProductSpace ℂ P1] [FiniteDimensional ℂ P1]
  [NormedAddCommGroup Q0] [InnerProductSpace ℂ Q0] [FiniteDimensional ℂ Q0]
  [NormedAddCommGroup Q1] [InnerProductSpace ℂ Q1] [FiniteDimensional ℂ Q1]
  {dP : P0 →ₗ[ℂ] P1} {dQ : Q0 →ₗ[ℂ] Q1}
  (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
  {h k r s : ℕ}
  (bH : Module.Basis (Fin h) ℂ (H0 dP)) (bH' : Module.Basis (Fin h) ℂ (H0 dQ))
  (bJ : Module.Basis (Fin k) ℂ (H1 dP)) (bJ' : Module.Basis (Fin k) ℂ (H1 dQ))
  (bA : Module.Basis (Fin r) ℂ (A dP)) (bB : Module.Basis (Fin r) ℂ (B dP))
  (bA' : Module.Basis (Fin s) ℂ (A dQ)) (bB' : Module.Basis (Fin s) ℂ (B dQ))

theorem originalConeFrameScalar_adapted (coneSection : IntegralConeSection f) :
    originalConeFrameScalar f hf coneSection (show (h+r)+(k+s)=(h+s)+(k+r) by omega)
      (originalInsertionAdaptedBasis0 dP bH bA)
      (originalInsertionAdaptedBasis1 dP bJ bB)
      (originalInsertionAdaptedBasis0 dQ bH' bA')
      (originalInsertionAdaptedBasis1 dQ bJ' bB') =
    originalConeActualAdaptedScalar f hf bH bH' bJ bJ' bA bB bA' bB' coneSection := by
  unfold originalConeFrameScalar originalConeActualAdaptedScalar
  congr 1

/-- In arbitrary original cochain frames, the actual normalized cone map is
the actual kernel/full-cokernel determinant transport after contraction. -/
theorem originalConeFrameTransport_cohomology
    (coneSection : IntegralConeSection f)
    (p0 : Module.Basis (Fin (h+r)) ℂ P0)
    (p1 : Module.Basis (Fin (k+r)) ℂ P1)
    (q0 : Module.Basis (Fin (h+s)) ℂ Q0)
    (q1 : Module.Basis (Fin (k+s)) ℂ Q1) :
    (originalConeFrameTransport f hf coneSection
      (show (h+r)+(k+s)=(h+s)+(k+r) by omega) p0 p1 q0 q1).trans
      (cohomologyDeterminantEquiv dQ bH' bJ' bA' bB') =
    (cohomologyDeterminantEquiv dP bH bJ bA bB).trans
      (originalConeActualCohomologyMap f hf) := by
  rw [originalConeFrameTransport_basis_independent f hf coneSection _ p0 p1 q0 q1
    (originalInsertionAdaptedBasis0 dP bH bA)
    (originalInsertionAdaptedBasis1 dP bJ bB)
    (originalInsertionAdaptedBasis0 dQ bH' bA')
    (originalInsertionAdaptedBasis1 dQ bJ' bB')]
  have he : originalConeFrameTransport f hf coneSection
      (show (h+r)+(k+s)=(h+s)+(k+r) by omega)
      (originalInsertionAdaptedBasis0 dP bH bA)
      (originalInsertionAdaptedBasis1 dP bJ bB)
      (originalInsertionAdaptedBasis0 dQ bH' bA')
      (originalInsertionAdaptedBasis1 dQ bJ' bB') =
      originalConeActualAdaptedTransport f hf bH bH' bJ bJ' bA bB bA' bB' coneSection := by
    unfold originalConeFrameTransport originalConeActualAdaptedTransport
    congr 1
    all_goals
      apply Units.ext
      exact originalConeFrameScalar_adapted f hf bH bH' bJ bJ' bA bB bA' bB' coneSection
  rw [he]
  exact originalConeActualAdaptedTransport_cohomology
    f hf bH bH' bJ bJ' bA bB bA' bB' coneSection

end ArithCoh.Faltings.RiemannRochConstruction
