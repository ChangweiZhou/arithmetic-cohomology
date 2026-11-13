import RequestProject.Faltings.Calculus.ActualHorizontalResidueSupportPoints
import RequestProject.Faltings.Calculus.ActualOriginalResidueRawNormalization
import RequestProject.Faltings.Calculus.ActualNativeOriginalPointNorm
import Mathlib.AlgebraicGeometry.FunctionField

/-! Actual original support point in EVERY genuine nonempty arithmetic frame.
Immediate consumer: geometric fibre coordinates on SAME omegaAdj(E)|E and
accepted SAME-e J*e(raw beta)=dt,then original FRR residue/norm comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped TensorProduct nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction
attribute [local instance] coordinateAlgebra
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance supportFrameGenericField :
    Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

/-- The actual original coordinate map loses no nonzero divisor coordinate. -/
theorem actualHorizontalResidueSupportCoordinateMap_injective (σ : K →+* ℂ)
    (i : actualHorizontalResidueSupportIndex C E σ) :
    Function.Injective (actualHorizontalResidueSupportCoordinateMap C E σ i) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) Γ(E.D,⊤) := coordinateAlgebra C.toProjectiveFlatRelativeCurve E
  letI : Algebra Γ(E.D,⊤) (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
    Algebra.TensorProduct.rightAlgebra
  letI : IsLocalization (Algebra.algebraMapSubmonoid Γ(E.D,⊤) (𝓞 K)⁰)
      (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
    IsLocalization.tensorRight (S := Γ(E.D,⊤)) (A := K) ((𝓞 K)⁰)
  have hi : Function.Injective (Algebra.TensorProduct.includeRight : Γ(E.D,⊤) →ₐ[𝓞 K]
      primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
    IsLocalization.injective _ (primeHorizontalCoordinate_denominators C.toProjectiveFlatRelativeCurve E)
  exact (actualHorizontalResidueSupportEmbedding C E σ i).injective.comp hi

/-- The SAME actual point before the original E→C closed immersion. -/
def actualHorizontalResidueDivisorPoint (σ : K →+* ℂ)
    (i : actualHorizontalResidueSupportIndex C E σ) : Spec (CommRingCat.of ℂ) ⟶ E.D :=
  Spec.map (CommRingCat.ofHom (actualHorizontalResidueSupportCoordinateMap C E σ i)) ≫
    E.D.isoSpec.inv

/-- Actual point commutative square,not a point-compatibility premise. -/
theorem actualHorizontalResidueDivisorPoint_arithmetic (σ : K →+* ℂ)
    (i : actualHorizontalResidueSupportIndex C E σ) :
    (actualHorizontalResidueSupportPoint C E σ i).val ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ =
      actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι := by
  simpa only [actualHorizontalResidueDivisorPoint,Category.assoc] using
    actualHorizontalResidueSupportPoint_arithmetic C E σ i

/-- Its arithmetic image is the ORIGINAL generic point of integral E. -/
theorem actualHorizontalResidueDivisorPoint_generic (σ : K →+* ℂ)
    (i : actualHorizontalResidueSupportIndex C E σ)
    (x : Spec (CommRingCat.of ℂ)) :
    actualHorizontalResidueDivisorPoint C E σ i x = genericPoint E.D := by
  let φ := actualHorizontalResidueSupportCoordinateMap C E σ i
  have hp : (Spec.map (CommRingCat.ofHom φ)) x =
      genericPoint (Spec (CommRingCat.of Γ(E.D,⊤))) := by
    rw [genericPoint_eq_bot_of_affine]
    change PrimeSpectrum.comap φ x = (⊥ : PrimeSpectrum Γ(E.D,⊤))
    have hx : x = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim _ _
    rw [hx]
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective φ
      (actualHorizontalResidueSupportCoordinateMap_injective C E σ i)
  change E.D.isoSpec.inv ((Spec.map (CommRingCat.ofHom φ)) x) = _
  rw [hp]
  exact genericPoint_eq_of_isOpenImmersion E.D.isoSpec.inv

/-- Every nonempty ORIGINAL arithmetic E-open contains the actual support
point image. Frame-membership is produced from integrality and the SAME map. -/
theorem actualHorizontalResidueDivisorPoint_range_open (σ : K →+* ℂ)
    (i : actualHorizontalResidueSupportIndex C E σ) (U : E.D.Opens) [Nonempty U] :
    Set.range (actualHorizontalResidueDivisorPoint C E σ i) ⊆ (U : Set E.D) := by
  rintro _ ⟨x,rfl⟩
  rw [actualHorizontalResidueDivisorPoint_generic]
  exact ((genericPoint_spec E.D).mem_open_set_iff U.isOpen).mpr
    (by simpa using (inferInstance : Nonempty U))

/-- Genuine factorization through ANY actual nonempty frame open. -/
def actualHorizontalResidueDivisorPointLift (σ : K →+* ℂ)
    (i : actualHorizontalResidueSupportIndex C E σ) (U : E.D.Opens) [Nonempty U] :
    Spec (CommRingCat.of ℂ) ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι (actualHorizontalResidueDivisorPoint C E σ i)
    (by simpa using actualHorizontalResidueDivisorPoint_range_open C E σ i U)

theorem actualHorizontalResidueDivisorPointLift_fac (σ : K →+* ℂ)
    (i : actualHorizontalResidueSupportIndex C E σ) (U : E.D.Opens) [Nonempty U] :
    actualHorizontalResidueDivisorPointLift C E σ i U ≫ U.ι =
      actualHorizontalResidueDivisorPoint C E σ i :=
  IsOpenImmersion.lift_fac _ _ _

/-- Genuine original residue fibre,retaining the actual sheaf pullback. -/
abbrev actualHorizontalResiduePointFibre (σ : K →+* ℂ)
    (i : actualHorizontalResidueSupportIndex C E σ) : ModuleCat ℂ :=
  (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj
    ((Scheme.Modules.pullback (actualHorizontalResidueDivisorPoint C E σ i)).obj
      (actualHorizontalResidueRestriction C E))

/-- Canonical pullback-composition comparison on SAME actual line and points.
This is a geometric fibre isomorphism,not a metric/isometry premise. -/
def actualHorizontalResidueComplexPointFibreIso (σ : K →+* ℂ)
    (i : actualHorizontalResidueSupportIndex C E σ) :
    (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj
      ((Scheme.Modules.pullback (actualHorizontalResidueSupportPoint C E σ i).val).obj
        (complexLine C.toProjectiveFlatRelativeCurve σ (actualHorizontalResidueLine C E))) ≅
      actualHorizontalResiduePointFibre C E σ i :=
  (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullbackComp (actualHorizontalResidueSupportPoint C E σ i).val
        (complexFibreι C.toProjectiveFlatRelativeCurve σ)).app (actualHorizontalResidueLine C E) ≪≫
      (Scheme.Modules.pullbackCongr (actualHorizontalResidueDivisorPoint_arithmetic C E σ i)).app
        (actualHorizontalResidueLine C E) ≪≫
      (Scheme.Modules.pullbackComp (actualHorizontalResidueDivisorPoint C E σ i) E.ι).symm.app
        (actualHorizontalResidueLine C E))

private def residuePointUnitFibreIso :
    (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj
      (SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf) ≅ ModuleCat.of ℂ ℂ :=
  (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      (tildeSelf (R := CommRingCat.of ℂ)).symm ≪≫
    ((tilde.toTildeΓNatIso (R := CommRingCat.of ℂ)).app (ModuleCat.of ℂ ℂ)).symm

omit [IsIntegral E.D] in
/-- Nonemptiness of the actual restriction frame follows from the SAME
ambient affine neighborhood already used by the residue map. -/
theorem actualHorizontalResidueRestrictionFrame_nonempty (k : actualResidueFrameIndex C)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)] :
    Nonempty (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1))
  exact ⟨⟨x.1,hV x.2⟩⟩

/-- Actual point-fibre coordinates are CONSTRUCTED from the genuine original
residue restriction frame and the PRODUCED point factorization. -/
def actualHorizontalResiduePointFibreCoordinate (k : actualResidueFrameIndex C)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
    (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ) :
    actualHorizontalResiduePointFibre C E σ i ≃ₗ[ℂ] ℂ := by
  let U := E.ι ⁻¹ᵁ actualResidueFrameOpen C E k
  letI : Nonempty U := actualHorizontalResidueRestrictionFrame_nonempty C E k V hV
  let F := actualHorizontalResidueRestriction C E
  let p := actualHorizontalResidueDivisorPoint C E σ i
  let pU := actualHorizontalResidueDivisorPointLift C E σ i U
  have hp : pU ≫ U.ι = p := actualHorizontalResidueDivisorPointLift_fac C E σ i U
  let e : (Scheme.Modules.pullback p).obj F ≅
      SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf :=
    (Scheme.Modules.pullbackCongr hp.symm).app F ≪≫
      (Scheme.Modules.pullbackComp pU U.ι).symm.app F ≪≫
      (Scheme.Modules.pullback pU).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app F ≪≫
          actualHorizontalResidueRestrictionFrame C E k) ≪≫ pullbackUnitIso pU
  exact ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso e ≪≫
    residuePointUnitFibreIso).toLinearEquiv


end ArithCoh.Faltings.RiemannRochConstruction
