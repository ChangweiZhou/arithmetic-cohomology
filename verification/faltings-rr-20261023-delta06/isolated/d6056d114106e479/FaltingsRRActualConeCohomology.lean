import FaltingsRRActualConeHarmonicSection
import RequestProject.DRR.ComplexComparison.ExteriorComparison

/-! PRIVATE SOURCE ASSEMBLY. The normalized original cone map,
not an arbitrary scalar map, induces the determinant of its actual H0 and
full-cokernel maps. The auxiliary harmonic coordinates only calculate this
algebraic map. No determinant norm is replaced by a standard inner product. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
open ArithCoh.DRR.ComplexComparison
namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem originalDetLineMap_coordinate
    {V0 V1 W0 W1 : Type*}
    [AddCommGroup V0] [Module ℂ V0] [AddCommGroup V1] [Module ℂ V1]
    [AddCommGroup W0] [Module ℂ W0] [AddCommGroup W1] [Module ℂ W1]
    {h k : ℕ} (b0 : Module.Basis (Fin h) ℂ V0)
    (b1 : Module.Basis (Fin k) ℂ V1) (c0 : Module.Basis (Fin h) ℂ W0)
    (c1 : Module.Basis (Fin k) ℂ W1)
    (F0 : V0 ≃ₗ[ℂ] W0) (F1 : V1 ≃ₗ[ℂ] W1) (x : DetLine h k V0 V1) :
    detLineCoordinate c0 c1 (detLineMap F0 F1 x) =
      (determinantScalar b0 c0 F0 * determinantScalar c1 b1 F1.symm) *
        detLineCoordinate b0 b1 x := by
  conv_lhs => rw [← detLineVector_reconstruct b0 b1 x]
  rw [LinearEquiv.map_smul, detLineMap_detLineVector, LinearEquiv.map_smul]
  simp only [detLineVector, detLineCoordinate_apply_tmul,
    LinearEquiv.coe_coe, detCoordinate_apply_detVector, smul_eq_mul,
    Module.Basis.det_map, Module.Basis.coe_map, Function.comp_def, Module.Basis.map_apply,
    determinantScalar]
  ring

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

/-- The literal harmonic conjugation of the original ordered cone split,
with its original section retained. -/
def originalConeActualCoordinates (coneSection : IntegralConeSection f) :
    ((H0 dP × A dP) × (H1 dQ × B dQ)) ≃ₗ[ℂ]
      ((H0 dQ × A dQ) × (H1 dP × B dP)) :=
  (((harmonicSourceCoordinates dP).symm.prodCongr
    (harmonicTargetCoordinates dQ).symm).trans
      (orderedIntegralConeSplit f hf coneSection)).trans
    ((harmonicSourceCoordinates dQ).prodCongr (harmonicTargetCoordinates dP))

/-- Evaluate the same original cone in its actual adapted coordinates.
The arbitrary section is compared to the retained harmonic section by the
accepted integral section-change shear, whose determinant is one. -/
theorem originalConeActualCoordinates_normalized (coneSection : IntegralConeSection f) :
    (-1 : ℂ)^((k+r)*(k+s+1)) *
      determinantScalar
        ((finProdBasis (finProdBasis bH bA) (finProdBasis bJ' bB')).reindex
          (finCongr (show (h+r)+(k+s) = (h+s)+(k+r) by omega)))
        (finProdBasis (finProdBasis bH' bA') (finProdBasis bJ bB))
        (originalConeActualCoordinates f hf coneSection) =
      (determinantScalar bH bH' (originalConeActualH0 f hf) *
        determinantScalar bJ' bJ (originalConeActualH1 f hf).symm) *
      (differentialDeterminant bA bB (dA dP) *
        determinantScalar bB' bA' (dA dQ).symm) := by
  let u : (H1 dQ × B dQ) →ₗ[ℂ] (H0 dP × A dP) :=
    (harmonicSourceCoordinates dP).toLinearMap ∘ₗ
      integralConeSectionChange f hf (originalConeActualSection f hf) coneSection ∘ₗ
        (harmonicTargetCoordinates dQ).symm.toLinearMap
  have hchange : originalConeActualCoordinates f hf coneSection =
      (upperShear u).trans
        (originalConeActualCoordinates f hf (originalConeActualSection f hf)) := by
    unfold originalConeActualCoordinates
    rw [orderedIntegralConeSplit_change f hf (originalConeActualSection f hf) coneSection]
    apply LinearEquiv.ext
    rintro ⟨p,q⟩
    simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      upperShear_apply, u, LinearMap.comp_apply, LinearEquiv.coe_coe,
      map_add, LinearEquiv.symm_apply_apply]
  let sourceFrame :=
    (finProdBasis (finProdBasis bH bA) (finProdBasis bJ' bB')).reindex
      (finCongr (show (h+r)+(k+s) = (h+s)+(k+r) by omega))
  let targetFrame := finProdBasis (finProdBasis bH' bA') (finProdBasis bJ bB)
  have hshear : determinantScalar sourceFrame sourceFrame (upperShear u) = 1 := by
    simp only [sourceFrame, finProdBasis, determinantScalar_reindex,
      determinantScalar_upperShear]
  have hsection :
      determinantScalar sourceFrame targetFrame (originalConeActualCoordinates f hf coneSection) =
        determinantScalar sourceFrame targetFrame
          (originalConeActualCoordinates f hf (originalConeActualSection f hf)) := by
    rw [hchange, determinantScalar_trans sourceFrame sourceFrame targetFrame, hshear, mul_one]
  change (-1 : ℂ)^((k+r)*(k+s+1)) *
    determinantScalar sourceFrame targetFrame (originalConeActualCoordinates f hf coneSection) = _
  rw [hsection]
  dsimp only [sourceFrame, targetFrame, originalConeActualCoordinates]
  rw [originalConeActualSection_block, originalConeBlockEquiv_determinant]
  change _ =
    (determinantScalar bH bH' (originalConeActualH0 f hf) *
      determinantScalar bJ' bJ (originalConeActualH1 f hf).symm) *
      (determinantScalar bA bB (dA dP) * determinantScalar bB' bA' (dA dQ).symm)
  calc
    _ = ((determinantScalar bH bH' (originalConeActualH0 f hf) *
          determinantScalar bJ' bJ (originalConeActualH1 f hf).symm) *
          (determinantScalar bA bB (dA dP) * determinantScalar bB' bA' (dA dQ).symm)) *
        ((-1 : ℂ)^((k+r)*(k+s+1)) *
          ((-1 : ℂ)^r * (-1 : ℂ)^(r*k+r*s+k*s))) := by ring
    _ = _ := by rw [originalCone_normalization_sign, mul_one]

/-- The actual full-cokernel arrow, rather than a chosen harmonic isomorphism. -/
def originalConeActualCohomologyMap :
    DetLine h k (H0 dP) (P1 ⧸ LinearMap.range dP) ≃ₗ[ℂ]
      DetLine h k (H0 dQ) (Q1 ⧸ LinearMap.range dQ) :=
  detLineMap (LinearEquiv.ofBijective f.H0map hf.1)
    (LinearEquiv.ofBijective f.H1map hf.2)

/-- The original cone's scalar in the actual harmonic-adapted cochain frames.
All off-diagonal chain-map blocks and the original cone section are retained. -/
def originalConeActualAdaptedScalar (coneSection : IntegralConeSection f) : ℂ :=
  (-1 : ℂ)^((k+r)*(k+s+1)) *
    determinantScalar
      ((finProdBasis (finProdBasis bH bA) (finProdBasis bJ' bB')).reindex
        (finCongr (show (h+r)+(k+s) = (h+s)+(k+r) by omega)))
      (finProdBasis (finProdBasis bH' bA') (finProdBasis bJ bB))
      (originalConeActualCoordinates f hf coneSection)

theorem originalConeActualAdaptedScalar_ne_zero (coneSection : IntegralConeSection f) :
    originalConeActualAdaptedScalar f hf bH bH' bJ bJ' bA bB bA' bB' coneSection ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (determinantScalar_ne_zero _ _ _)

def originalConeActualAdaptedTransport (coneSection : IntegralConeSection f) :
    DetLine (h+r) (k+r) P0 P1 ≃ₗ[ℂ] DetLine (h+s) (k+s) Q0 Q1 :=
  coordinateDetTransport
    (originalInsertionAdaptedBasis0 dP bH bA)
    (originalInsertionAdaptedBasis1 dP bJ bB)
    (originalInsertionAdaptedBasis0 dQ bH' bA')
    (originalInsertionAdaptedBasis1 dQ bJ' bB')
    (Units.mk0 (originalConeActualAdaptedScalar f hf bH bH' bJ bJ' bA bB bA' bB' coneSection)
      (originalConeActualAdaptedScalar_ne_zero f hf bH bH' bJ bJ' bA bB bA' bB' coneSection))

private theorem originalConeActualCohomology_coordinate
    (x : DetLine h k (H0 dP) (P1 ⧸ LinearMap.range dP)) :
    detLineCoordinate bH' (bJ'.map (cokernelHarmonicEquiv dQ).symm)
      (originalConeActualCohomologyMap f hf x) =
    (determinantScalar bH bH' (originalConeActualH0 f hf) *
      determinantScalar bJ' bJ (originalConeActualH1 f hf).symm) *
      detLineCoordinate bH (bJ.map (cokernelHarmonicEquiv dP).symm) x := by
  rw [originalConeActualCohomologyMap, originalDetLineMap_coordinate]
  congr 2
  unfold determinantScalar
  rw [Module.Basis.det_map]
  congr 1

/-- The original normalized cone commutes with the EXISTING actual
cohomology determinant contraction. Both acyclic determinants cancel with
their derived values; neither a cohomology isometry nor a scalar is assumed. -/
theorem originalConeActualAdaptedTransport_cohomology
    (coneSection : IntegralConeSection f) :
    (originalConeActualAdaptedTransport f hf bH bH' bJ bJ' bA bB bA' bB' coneSection).trans
      (cohomologyDeterminantEquiv dQ bH' bJ' bA' bB') =
    (cohomologyDeterminantEquiv dP bH bJ bA bB).trans
      (originalConeActualCohomologyMap f hf) := by
  apply LinearEquiv.ext
  intro x
  apply (detLineCoordinate bH' (bJ'.map (cokernelHarmonicEquiv dQ).symm)).injective
  simp only [LinearEquiv.trans_apply]
  rw [originalInsertion_cohomology_coordinates,
    originalConeActualCohomology_coordinate f hf bH bH' bJ bJ',
    originalInsertion_cohomology_coordinates]
  simp only [LinearEquiv.map_smul, detLineCoordinate_detLineVector,
    smul_eq_mul, mul_one]
  rw [originalConeActualAdaptedTransport, coordinateDetTransport_square]
  simp only [Units.val_mk0, originalConeActualAdaptedScalar]
  rw [originalConeActualCoordinates_normalized]
  have hinv := determinantScalar_symm_mul bA' bB' (dA dQ)
  change determinantScalar bB' bA' (dA dQ).symm *
    differentialDeterminant bA' bB' (dA dQ) = 1 at hinv
  change differentialDeterminant bA' bB' (dA dQ) *
      (((determinantScalar bH bH' (originalConeActualH0 f hf) *
          determinantScalar bJ' bJ (originalConeActualH1 f hf).symm) *
        (differentialDeterminant bA bB (dA dP) *
          determinantScalar bB' bA' (dA dQ).symm)) *
        detLineCoordinate _ _ x) = _
  calc
    _ = (determinantScalar bH bH' (originalConeActualH0 f hf) *
          determinantScalar bJ' bJ (originalConeActualH1 f hf).symm) *
        (differentialDeterminant bA bB (dA dP) * detLineCoordinate _ _ x) *
        (determinantScalar bB' bA' (dA dQ).symm *
          differentialDeterminant bA' bB' (dA dQ)) := by ring
    _ = _ := by rw [hinv,mul_one]

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalConeActualCoordinates_normalized
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalConeActualAdaptedTransport_cohomology
