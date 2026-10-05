module

public import RequestProject.SerreLambda.S3BSerreFiniteModel
public import RequestProject.SerreLambda.FiniteModelCodifferentTensor
public import RequestProject.NumberField.Codifferent
public import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# The codifferent-valued consumer of the actual finite-model Serre map

This is the literal codifferent tensor of `arithmeticS3BSerreFiniteComparison`,
followed by the finite-projective tensor-dual isomorphism. Its target is the
complete reversed codifferent complex, with the negative transpose and full
cokernel. Flatness of the number-field codifferent proves the quasi-isomorphism.

The component formulas use the actual finite-model map and the field trace.
The geometric coefficient-Cech identification and its trace square are separate
from this algebraic consumer and are not asserted here.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open NumberField TensorProduct ArithCoh.Curves ArithCoh.PNSerre
open ArithCoh.RelativeCanonical ArithCoh.Projective

namespace ArithCoh.SerreLambda

section FiniteCoordinates

variable {R : Type} [CommRing R]
  {C0 C1 : Type} [AddCommGroup C0] [AddCommGroup C1] [Module R C0] [Module R C1]
  {δ : C0 →ₗ[R] C1} (M : FiniteProjectiveModel R δ) (s : ℤ)

/-- The source coordinates of the actual chain isomorphism. -/
@[reassoc] theorem finiteModelCodifferentTensorIso_source_coordinates :
    (finiteModelCodifferentTensorIso M s).hom.f (s - 1) ≫
        (finiteModelCodifferentReversedSourceIso M s).hom =
      (finiteModelCodifferentTensorSourceIso M s).hom ≫
        (codifferentTensorDualEquiv R M.P1).toModuleIso.hom := by
  change (finiteModelCodifferentTensorTermIso M s (s - 1)).hom ≫ _ = _
  simp only [finiteModelCodifferentTensorTermIso, dif_pos,
    finiteModelCodifferentTensorSourceComparison, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The target coordinates of the actual chain isomorphism. -/
@[reassoc] theorem finiteModelCodifferentTensorIso_target_coordinates :
    (finiteModelCodifferentTensorIso M s).hom.f s ≫
        (finiteModelCodifferentReversedTargetIso M s).hom =
      (finiteModelCodifferentTensorTargetIso M s).hom ≫
        (codifferentTensorDualEquiv R M.P0).toModuleIso.hom := by
  change (finiteModelCodifferentTensorTermIso M s s).hom ≫ _ = _
  simp only [finiteModelCodifferentTensorTermIso,
    dif_neg (show s ≠ s - 1 by omega), dif_pos,
    finiteModelCodifferentTensorTargetComparison, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The highest homology is the entire codifferent cokernel. -/
def finiteModelCodifferentReversedHomologyIso :
    (finiteModelCodifferentReversedComplex M s).homology s ≅
      ModuleCat.of R (RevH1 R M.d) :=
  (twoTermCochain (revD R M.d)).extendHomologyIso
      (ComplexShape.embeddingUpIntGE (s - 1))
      (j := 1) (by change s - 1 + (1 : ℤ) = s; omega) ≪≫
    (twoTermCochain (revD R M.d)).homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫
      (twoTermCochainH1Data (revD R M.d)).homologyIso

end FiniteCoordinates

section ArithmeticComparison

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

/-- Tensoring is exact because the actual codifferent module is projective,
hence flat; both finite limits and finite colimits are preserved. -/
theorem codifferentTensorLeft_preservesHomology :
    (MonoidalCategory.tensorLeft (ModuleCat.of (𝓞 K) (Dinv ℤ (𝓞 K)))).PreservesHomology := by
  letI : Module.Projective (𝓞 K) (Dinv ℤ (𝓞 K)) := NF.dinv_projective K
  letI : Module.Flat (𝓞 K) (Dinv ℤ (𝓞 K)) := inferInstance
  haveI : PreservesFiniteLimits
      (MonoidalCategory.tensorLeft (ModuleCat.of (𝓞 K) (Dinv ℤ (𝓞 K)))) := inferInstance
  haveI : PreservesFiniteColimits
      (MonoidalCategory.tensorLeft (ModuleCat.of (𝓞 K) (Dinv ℤ (𝓞 K)))) := inferInstance
  infer_instance

/-- The coefficient tensor of the actual translated geometric finite model. -/
def arithmeticSerreCodifferentTensorModel : CochainComplex (ModuleCat (𝓞 K)) ℤ :=
  ((MonoidalCategory.tensorLeft (ModuleCat.of (𝓞 K) (Dinv ℤ (𝓞 K)))).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (arithmeticSerreTranslatedModel C L hL)

/-- The full reversed codifferent complex of the original finite model. -/
def arithmeticSerreCodifferentReversedComplex : CochainComplex (ModuleCat (𝓞 K)) ℤ :=
  finiteModelCodifferentReversedComplex
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) C.dimension

/-- The literal map obtained by tensoring the actual geometric-roof Serre map
and then applying the canonical tensor-dual isomorphism. -/
def arithmeticS3BSerreCodifferentComparison :
    arithmeticSerreCodifferentTensorModel C L hL ⟶
      arithmeticSerreCodifferentReversedComplex C L hL :=
  ((MonoidalCategory.tensorLeft (ModuleCat.of (𝓞 K) (Dinv ℤ (𝓞 K)))).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (arithmeticS3BSerreFiniteComparison C L hL) ≫
      (finiteModelCodifferentTensorIso
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) C.dimension).hom

theorem arithmeticS3BSerreCodifferentComparison_quasiIso :
    QuasiIso (arithmeticS3BSerreCodifferentComparison C L hL) := by
  let F := MonoidalCategory.tensorLeft (ModuleCat.of (𝓞 K) (Dinv ℤ (𝓞 K)))
  letI : F.PreservesHomology := codifferentTensorLeft_preservesHomology (K := K)
  letI := arithmeticS3BSerreFiniteComparison_quasiIso C L hL
  haveI : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (arithmeticS3BSerreFiniteComparison C L hL)) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology
      (arithmeticS3BSerreFiniteComparison C L hL) F
  exact inferInstanceAs (QuasiIso (_ ≫ _))

/-- The two nonzero positions are exactly `c,c+1=N`. -/
theorem arithmeticSerreCodifferentReversedComplex_degrees :
    arithmeticSerreCodifferentReversedComplex C L hL =
      (twoTermCochain (revD (𝓞 K)
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).d)).extend
          (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)) := by
  unfold arithmeticSerreCodifferentReversedComplex finiteModelCodifferentReversedComplex
  have h : (C.dimension : ℤ) - 1 = (C.codimension : ℤ) := by
    have := C.codimension_add_one
    omega
  rw [h]

/-- In the target's two coordinates the original minus transpose is unchanged. -/
theorem arithmeticSerreCodifferentReversedComplex_d_coordinates :
    (finiteModelCodifferentReversedSourceIso
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) C.dimension).inv ≫
      (arithmeticSerreCodifferentReversedComplex C L hL).d
        ((C.dimension : ℤ) - 1) C.dimension ≫
      (finiteModelCodifferentReversedTargetIso
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) C.dimension).hom =
      ModuleCat.ofHom (revD (𝓞 K)
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).d) :=
  finiteModelCodifferentReversed_d_coordinates
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) C.dimension

/-- No torsion quotient is taken in the highest homology of the target. -/
def arithmeticSerreCodifferentReversedHomologyIso :
    (arithmeticSerreCodifferentReversedComplex C L hL).homology C.dimension ≅
      ModuleCat.of (𝓞 K) (RevH1 (𝓞 K)
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).d) :=
  finiteModelCodifferentReversedHomologyIso
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) C.dimension

/-- The actual quasi-isomorphism identifies highest source homology with the
whole codifferent cokernel, including any torsion. -/
def arithmeticS3BSerreCodifferentHomologyIso :
    (arithmeticSerreCodifferentTensorModel C L hL).homology C.dimension ≅
      ModuleCat.of (𝓞 K) (RevH1 (𝓞 K)
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).d) := by
  letI := arithmeticS3BSerreCodifferentComparison_quasiIso C L hL
  exact asIso (homologyMap (arithmeticS3BSerreCodifferentComparison C L hL) C.dimension) ≪≫
    arithmeticSerreCodifferentReversedHomologyIso C L hL

/-- The actual ordinary Serre functional in the first of the two positions. -/
def arithmeticS3BSerreFiniteSourceComponent :
    (arithmeticSerreTranslatedModel C L hL).X ((C.dimension : ℤ) - 1) →ₗ[𝓞 K]
      Module.Dual (𝓞 K) (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1 :=
  ((arithmeticS3BSerreFiniteComparison C L hL).f ((C.dimension : ℤ) - 1) ≫
    (finiteModelShiftedDualSourceIso
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) C.dimension).hom).hom

/-- The actual ordinary Serre functional in the last position. -/
def arithmeticS3BSerreFiniteTargetComponent :
    (arithmeticSerreTranslatedModel C L hL).X C.dimension →ₗ[𝓞 K]
      Module.Dual (𝓞 K) (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0 :=
  ((arithmeticS3BSerreFiniteComparison C L hL).f C.dimension ≫
    (finiteModelShiftedDualTargetIso
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) C.dimension).hom).hom

/-- The exact codifferent functional on a pure tensor in the first position. -/
theorem arithmeticS3BSerreCodifferentComparison_source_apply
    (η : Dinv ℤ (𝓞 K))
    (q : (arithmeticSerreTranslatedModel C L hL).X ((C.dimension : ℤ) - 1))
    (p : (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1) (a : 𝓞 K) :
    ((finiteModelCodifferentReversedSourceIso
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) C.dimension).hom.hom
      ((arithmeticS3BSerreCodifferentComparison C L hL).f ((C.dimension : ℤ) - 1)
        (η ⊗ₜ[𝓞 K] q))) p a =
      η (arithmeticS3BSerreFiniteSourceComponent C L hL q p * a) := by
  have h := congrArg (fun f => f.hom
      (η ⊗ₜ[𝓞 K] ((arithmeticS3BSerreFiniteComparison C L hL).f
        ((C.dimension : ℤ) - 1) q)))
    (finiteModelCodifferentTensorIso_source_coordinates
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) (C.dimension : ℤ))
  change _ = codifferentTensorDualEquiv (𝓞 K)
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1
      (η ⊗ₜ[𝓞 K] arithmeticS3BSerreFiniteSourceComponent C L hL q) p a
  exact congrArg (fun r => r p a) h

/-- The exact codifferent functional on a pure tensor in the last position. -/
theorem arithmeticS3BSerreCodifferentComparison_target_apply
    (η : Dinv ℤ (𝓞 K)) (q : (arithmeticSerreTranslatedModel C L hL).X C.dimension)
    (p : (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0) (a : 𝓞 K) :
    ((finiteModelCodifferentReversedTargetIso
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) C.dimension).hom.hom
      ((arithmeticS3BSerreCodifferentComparison C L hL).f C.dimension
        (η ⊗ₜ[𝓞 K] q))) p a =
      η (arithmeticS3BSerreFiniteTargetComponent C L hL q p * a) := by
  have h := congrArg (fun f => f.hom
      (η ⊗ₜ[𝓞 K] ((arithmeticS3BSerreFiniteComparison C L hL).f C.dimension q)))
    (finiteModelCodifferentTensorIso_target_coordinates
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) (C.dimension : ℤ))
  change _ = codifferentTensorDualEquiv (𝓞 K)
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0
      (η ⊗ₜ[𝓞 K] arithmeticS3BSerreFiniteTargetComponent C L hL q) p a
  exact congrArg (fun r => r p a) h

/-- Evaluation at one is the actual integral adjunction, in the first position. -/
theorem arithmeticS3BSerreCodifferentComparison_source_atOne
    (η : Dinv ℤ (𝓞 K))
    (q : (arithmeticSerreTranslatedModel C L hL).X ((C.dimension : ℤ) - 1))
    (p : (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1) :
    codifferentDualEquiv
      ((finiteModelCodifferentReversedSourceIso
          (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) C.dimension).hom.hom
        ((arithmeticS3BSerreCodifferentComparison C L hL).f ((C.dimension : ℤ) - 1)
          (η ⊗ₜ[𝓞 K] q))) p =
      η (arithmeticS3BSerreFiniteSourceComponent C L hL q p) := by
  rw [codifferentDualEquiv_apply,
    arithmeticS3BSerreCodifferentComparison_source_apply, mul_one]

/-- Evaluation at one is the actual integral adjunction, in the last position. -/
theorem arithmeticS3BSerreCodifferentComparison_target_atOne
    (η : Dinv ℤ (𝓞 K)) (q : (arithmeticSerreTranslatedModel C L hL).X C.dimension)
    (p : (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0) :
    codifferentDualEquiv
      ((finiteModelCodifferentReversedTargetIso
          (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) C.dimension).hom.hom
        ((arithmeticS3BSerreCodifferentComparison C L hL).f C.dimension
          (η ⊗ₜ[𝓞 K] q))) p =
      η (arithmeticS3BSerreFiniteTargetComponent C L hL q p) := by
  rw [codifferentDualEquiv_apply,
    arithmeticS3BSerreCodifferentComparison_target_apply, mul_one]

/-- The codifferent identification makes the first component the field trace
of the actual ordinary Serre functional, with no supplied trace premise. -/
theorem arithmeticS3BSerreCodifferentComparison_source_trace
    (x : NF.codiffSub K)
    (q : (arithmeticSerreTranslatedModel C L hL).X ((C.dimension : ℤ) - 1))
    (p : (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1) :
    (codifferentDualEquiv
      ((finiteModelCodifferentReversedSourceIso
          (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) C.dimension).hom.hom
        ((arithmeticS3BSerreCodifferentComparison C L hL).f ((C.dimension : ℤ) - 1)
          (NF.codifferentEquivZDual K x ⊗ₜ[𝓞 K] q))) p : ℚ) =
      Algebra.trace ℚ K ((x : K) *
        (arithmeticS3BSerreFiniteSourceComponent C L hL q p : K)) := by
  rw [arithmeticS3BSerreCodifferentComparison_source_atOne,
    NF.codifferentEquivZDual_apply]

/-- The codifferent identification makes the last component the field trace
of the actual ordinary Serre functional. -/
theorem arithmeticS3BSerreCodifferentComparison_target_trace
    (x : NF.codiffSub K) (q : (arithmeticSerreTranslatedModel C L hL).X C.dimension)
    (p : (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0) :
    (codifferentDualEquiv
      ((finiteModelCodifferentReversedTargetIso
          (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) C.dimension).hom.hom
        ((arithmeticS3BSerreCodifferentComparison C L hL).f C.dimension
          (NF.codifferentEquivZDual K x ⊗ₜ[𝓞 K] q))) p : ℚ) =
      Algebra.trace ℚ K ((x : K) *
        (arithmeticS3BSerreFiniteTargetComponent C L hL q p : K)) := by
  rw [arithmeticS3BSerreCodifferentComparison_target_atOne,
    NF.codifferentEquivZDual_apply]

section LiftIndependence

variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]

/-- Changing the compatible lift through the fixed actual geometric roof
gives a chain-homotopic codifferent comparison. -/
theorem arithmeticS3BSerreCodifferentComparison_lift_independent
    (v : arithmeticSerreTranslatedModel C L hL ⟶
      serreCechTotal (𝓞 K) C.dimension (s3bSerreTruncation C L))
    (hv : Homotopy (v ≫ s3bSerreGeometricRoofRight C L hL)
      (arithmeticSerreTranslatedModelToCech C L hL)) :
    Nonempty (Homotopy
      (((MonoidalCategory.tensorLeft
        (ModuleCat.of (𝓞 K) (Dinv ℤ (𝓞 K)))).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (v ≫ s3bSerreGeometricRoofLeft C L ≫
            arithmeticS3BFiniteTrace C.toProjectiveFlatRelativeCurve L hL
              (by have h := C.codimension_add_one; omega)) ≫
        (finiteModelCodifferentTensorIso
          (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) C.dimension).hom)
      (arithmeticS3BSerreCodifferentComparison C L hL)) := by
  obtain ⟨h⟩ := s3bSerreFiniteComparison_lift_independent C L hL v hv
  let F := MonoidalCategory.tensorLeft (ModuleCat.of (𝓞 K) (Dinv ℤ (𝓞 K)))
  exact ⟨(F.mapHomotopy h).compRight (finiteModelCodifferentTensorIso
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) C.dimension).hom⟩

end LiftIndependence

end ArithmeticComparison

end ArithCoh.SerreLambda
