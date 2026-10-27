import FaltingsRROriginalPointUnitNormalization
import FaltingsRRHorizontalSectionMetricDeterminant
import FaltingsRROriginalPointFunctional
import FaltingsRRHorizontalTensorPointSquare
import FaltingsRRHorizontalSectionDeterminant
import FaltingsRRActualPositiveSectionZeroIdeal
import RequestProject.RelativeCanonical.CartierGeometricPointFrameChange
import RequestProject.Archimedean.OriginalTensorPullbackNormalization

/-! SOURCE ONLY / UNCOMPILED. The canonical positive singleton section in the
SAME original Green fibre coordinates. The finite meeting, its full ring and
both original singleton unit factors are retained. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda ArithCoh.TwistGeneration
open ArithCoh.Faltings.Calculus
open scoped Classical TensorProduct BigOperators
local macro "sectionGreenLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenMeeting%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeMeeting
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenOriginal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenZero%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPositiveSectionZeroIdeal
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenMetric%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenInverse%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimeInverseEvaluation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenSelected%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalSelectedAwayCoordinate
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenAway%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticAwayGreen
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenGenerator%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalOriginalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenChart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalTensorChart
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenVertical%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalComplexUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
attribute [local instance] coordinateAlgebra

private theorem originalFiniteRing_no_complex_point
    (B : Type) [CommRing B] [Finite B] (f : B →+* ℂ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    False := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := congrArg f (card_nsmul_eq_zero' (x := (1 : B)))
  have hz : (Nat.card B : ℂ) = 0 := by simpa using h
  exact (Nat.cast_ne_zero.mpr (Nat.card_ne_zero (α := B))) hz

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
local notation "Prime" => (sectionGreenLines% actualRRPrime) C
local notation "One" => SheafOfModules.unit C.X.ringCatSheaf

/-- Distinct original horizontal prime supports are disjoint after the fixed
complex embedding. The proof uses the FULL finite meeting ring, so it does
not replace a thickening by its reduced support. -/
theorem actualRRDistinctHorizontalPrimePoints_ne
    (p q : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    (hq : (C.f q.1).asIdeal = ⊥) (hpq : p ≠ q) (σ : K →+* ℂ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let E :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  (sectionGreenLines% actualRRHorizontalCartier) C hregular hdim p hp
    let F := (sectionGreenLines% actualRRHorizontalCartier) C hregular hdim q hq
    letI : IsIntegral E.D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C p
    letI : IsIntegral F.D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C q
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
    letI : Field (primeHorizontalGenericField C F) := primeHorizontalGenericField_field C F
    letI : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
    letI : FiniteDimensional K (primeHorizontalGenericField C F) := primeHorizontalGenericField_finite C F
    letI : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
    letI : Algebra.IsSeparable K (primeHorizontalGenericField C F) := primeHorizontalGenericField_separable C F
    ∀ (a : primeHorizontalPointIndex K (primeHorizontalGenericField C E))
      (b : primeHorizontalPointIndex K (primeHorizontalGenericField C F)),
      primeHorizontalOriginalPoint C E σ a ≠ primeHorizontalOriginalPoint C F σ b := by
  let E := (sectionGreenLines% actualRRHorizontalCartier) C hregular hdim p hp
  let F := (sectionGreenLines% actualRRHorizontalCartier) C hregular hdim q hq
  letI : IsIntegral E.D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C p
  letI : IsIntegral F.D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C q
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
  letI : Field (primeHorizontalGenericField C F) := primeHorizontalGenericField_field C F
  letI : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
  letI : FiniteDimensional K (primeHorizontalGenericField C F) := primeHorizontalGenericField_finite C F
  letI : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
  letI : Algebra.IsSeparable K (primeHorizontalGenericField C F) := primeHorizontalGenericField_separable C F
  intro a b hab
  let ep := actualRRRestrictionSupportPoint C E σ a ≫ arithmeticComplexSupportFirst C σ E
  let eq := actualRRRestrictionSupportPoint C F σ b ≫ arithmeticComplexSupportFirst C σ F
  have hp' : ep ≫ E.ι = (primeHorizontalOriginalPoint C E σ a).val ≫ complexFibreι C σ := by
    rw [ep, Category.assoc, ← arithmeticComplexSupportInclusion_first]
    simpa only [actualRRRestrictionSupportPoint, Category.assoc] using
      congrArg (fun f => f ≫ complexFibreι C σ)
        (primeHorizontalActualSupport_component C E σ a)
  have hq' : eq ≫ F.ι = (primeHorizontalOriginalPoint C F σ b).val ≫ complexFibreι C σ := by
    rw [eq, Category.assoc, ← arithmeticComplexSupportInclusion_first]
    simpa only [actualRRRestrictionSupportPoint, Category.assoc] using
      congrArg (fun f => f ≫ complexFibreι C σ)
        (primeHorizontalActualSupport_component C F σ b)
  let z : Spec (CommRingCat.of ℂ) ⟶ (sectionGreenMeeting% actualRRPrimeMeeting) C p q :=
    pullback.lift ep eq (hp'.trans ((congrArg
      (fun x : ComplexRationalPoint C σ => x.val ≫ complexFibreι C σ) hab).trans hq'.symm))
  letI := actualRRHorizontalPrimeMeeting_sectionsFinite C hregular hdim p q hp hpq
  exact originalFiniteRing_no_complex_point
    Γ((sectionGreenMeeting% actualRRPrimeMeeting) C p q, ⊤)
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.comp z.appTop.hom)


section CanonicalContraction
variable (q : ((sectionGreenLines% actualRRPrime) C))
local notation "Iq" => (sectionGreenLines% actualRRPrimeNegative) C q
local notation "Pq" => (sectionGreenLines% actualRRPrimePositive) C hregular hdim q
local notation "hIq" => (sectionGreenLines% actualRRPrimeNegative_locallyRankOne)
  C hregular hdim q
local notation "iq" => (sectionGreenLines% actualRRPrimeImmersion) C q
local notation "sq" => (sectionGreenOriginal% actualRRPrimeSingletonCanonicalSection)
  C hregular hdim q
local notation "word" => (sectionGreenZero% positiveZeroWordIso) C hregular hdim q
local notation "eval" => (sectionGreenLines% actualRRPrimeNegativePositiveIso)
  C hregular hdim q
local notation "cI" => commonFrames Iq Iq hIq hIq
local notation "cancelU" => (sectionGreenCancel% actualRRPositiveCancellationCover)
  C hregular hdim q One (locallyRankOne_unit C.X)

/-- Contraction against the original positive singleton section is exactly
its original ideal inclusion, after removing the two specified right units.
This is a map equation, with no freely supplied pointwise normalization. -/
theorem actualRRPrimeSingletonCanonicalSection_contraction :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (sheafTensorRightUnitIso Iq).inv ≫
      sheafTensorMap (𝟙 Iq) (sq ≫ (word).hom) ≫ (eval).hom =
        immersionIdealInclusion iq := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let V : C.X → C.X.Opens := fun t => (cI).U t ⊓ cancelU t
  have hV : (⨆ t, V t) = ⊤ := by
    apply top_unique
    intro t ht
    exact Opens.mem_iSup.mpr ⟨t, (cI).mem t,
      (commonFrames Iq Pq hIq
        ((sectionGreenLines% actualRRPrimePositive_locallyRankOne)
          C hregular hdim q)).mem t,
      (localFrames_of_locallyRankOne One (locallyRankOne_unit C.X) t).choose_spec.1⟩
  have hlocal (t : C.X) (W : C.X.Opens) (hW : W ≤ V t) (z : Γ(Iq, W)) :
      ((sheafTensorRightUnitIso Iq).inv ≫
        sheafTensorMap (𝟙 Iq) (sq ≫ (word).hom) ≫ (eval).hom).app W z =
          (immersionIdealInclusion iq).app W z := by
    have hWt : W ≤ (cI).U t := hW.trans inf_le_left
    have hWc : W ≤ cancelU t := hW.trans inf_le_right
    have hinv : (sheafTensorRightUnitIso Iq).inv.app W z =
        sheafTensorSection Iq One W (z ⊗ₜ[Γ(C.X, W)] (1 : Γ(C.X, W))) := by
      apply (ConcreteCategory.bijective_of_isIso
        ((sheafTensorRightUnitIso Iq).hom.app W)).1
      rw [(sectionGreenZero% positiveZeroRightUnit_tmul), one_smul]
      exact congrArg (fun a => a.app W z) (sheafTensorRightUnitIso Iq).inv_hom_id
    change (eval).hom.app W ((sheafTensorMap (𝟙 Iq) (sq ≫ (word).hom)).app W
      ((sheafTensorRightUnitIso Iq).inv.app W z)) = _
    rw [hinv, sheafTensorSection_map]
    change (eval).hom.app W (sheafTensorSection Iq Pq W
      (z ⊗ₜ[Γ(C.X, W)] (word).hom.app W ((sq).app W 1))) = _
    rw [(sectionGreenInverse% actualRRPrimeNegativePositiveIso_section_coordinates)
      C hregular hdim q t W hWt,
      (sectionGreenZero% positiveZeroWord_coordinate)
        C hregular hdim q t t W hWt hWc]
    have hz : z = (((cI).B t).e W hWt z) • (((cI).B t).e W hWt).symm 1 := by
      apply (((cI).B t).e W hWt).injective
      simp only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    conv_rhs => rw [hz, map_smul]
    rfl
  apply Scheme.Modules.hom_ext
  intro W
  ext z
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨(One).presheaf, (One).isSheaf⟩
    (fun t => W ⊓ V t) W (fun _ => homOfLE inf_le_left)
    (chartMap_cover V hV W) _ _ (fun t => ?_)
  rw [moduleHom_res, moduleHom_res]
  exact hlocal t (W ⊓ V t) inf_le_right _
end CanonicalContraction


section OriginalIdealFunctional
variable (q : ((sectionGreenLines% actualRRPrime) C)) (σ : K →+* ℂ) (x : ComplexRationalPoint C σ)
local notation "Iq" => (sectionGreenLines% actualRRPrimeNegative) C q
local notation "iq" => (sectionGreenLines% actualRRPrimeImmersion) C q
local notation "PB" => Scheme.Modules.pullback (complexFibreι C σ)
local instance : IsClosedImmersion iq := (sectionGreenLines% actualRRPrimeImmersion_isClosedImmersion) C q
/-- The literal fibre functional of the original ideal inclusion. -/
def actualRRPrimeIdealPointFunctional :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    GeometricComplexPointFibre ((PB).obj Iq) x.val →ₗ[ℂ] ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((sectionGreenMetric% actualRRUnitPointGreenDatum) C σ x).coordinate.toLinearMap.comp
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
      ((Scheme.Modules.pullback x.val).map ((PB).map (immersionIdealInclusion iq)))).hom

variable (U : C.X.Opens) (hU : IsAffineOpen U)
  (e : ((sectionGreenLines% actualRRPrimeNegative) C q).restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- The retained native ideal basis was obtained from THIS arithmetic frame.
Its scalar is therefore the literal inclusion of the original frame vector. -/
private theorem actualRRPrimeNativeFrame_coefficient :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointFunctionalLocalCoefficient Iq (immersionIdealInclusion iq) U e =
      ((sectionGreenGenerator% actualRRHorizontalAffine_originalNativeBasis)
        C q U e ()).val := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let j := iq ∣_ U
  let er := (sectionGreenGenerator% actualRRHorizontalAffine_originalRestrictedFrame)
    C q U e
  have hinc : er.inv ≫ immersionIdealInclusion j =
      e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map (immersionIdealInclusion iq) ≫
        (Scheme.Modules.restrictUnitIso U.ι).hom := by
    dsimp only [er, sectionGreenGenerator% actualRRHorizontalAffine_originalRestrictedFrame,
      Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv]
    rw [Category.assoc, originalClosedIdealIso_inclusion,
      originalOpenCartesianIdealIso_inclusion,
      ← Category.assoc, ← Functor.map_comp, originalClosedIdealIso_inv_inclusion]
  rw [originalPointFunctionalLocalCoefficient_restrict]
  rw [← hinc]
  change (immersionIdealInclusion j).app ⊤ (er.inv.app ⊤ 1) = _
  simp only [sectionGreenGenerator% actualRRHorizontalAffine_originalNativeBasis,
    originalImmersionIdeal_nativeBasisOfLineFrame, Basis.map_apply,
    Basis.singleton_apply, LinearEquiv.trans_apply, immersionIdealInclusion_app_eq]
  congr 1
  simp [lineCoordinatesOfRestrictionIso, moduleRankFrameOfRestrictionIso,
    moduleRankFrameOfOverIso, overFrameCoordinates, overFreeIsoOfRestrictIso,
    freeOneIso, Scheme.Modules.restrictUnitIso, er]

variable (hq : (C.f q.1).asIdeal = ⊥)
local notation "Eq" => (sectionGreenLines% actualRRHorizontalCartier) C hregular hdim q hq
local instance : IsIntegral (Eq).D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C q
local instance : IsAffine U.toScheme := hU
local instance : Algebra (𝓞 K) Γ(U.toScheme, ⊤) := (U.ι ≫ C.f).sectionsAlgebra ⊤
local instance : Field (primeHorizontalGenericField C Eq) := primeHorizontalGenericField_field C Eq
local instance : FiniteDimensional K (primeHorizontalGenericField C Eq) := primeHorizontalGenericField_finite C Eq
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C Eq) := primeHorizontalGenericField_separable C Eq
local notation "S" => Γ(U.toScheme, ⊤)
local notation "u" => (sectionGreenChart% actualRRHorizontalAffine_originalTensorChart) C U hU σ
local instance : IsOpenImmersion u := (sectionGreenChart% actualRRHorizontalAffine_originalTensorChart_open) C U hU σ
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The selected off-support scalar is the ORIGINAL ideal inclusion on the
actual fibre. This is the data-level normalization needed by the inverse
coordinate; no Green value occurs in this equality. -/
private theorem actualRRPrimeAwayCoordinate_inclusion
    (W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).affineOpens)
    (hAway : ∀ b : primeHorizontalPointIndex K (primeHorizontalGenericField C Eq),
      (primeHorizontalOriginalPoint C Eq σ b).val default ∉ (u ''ᵁ W.1))
    (hxW : Set.range x.val ⊆ (u ''ᵁ W.1 : Set (complexFibre C σ)))
    (v : GeometricComplexPointFibre ((PB).obj Iq) x.val) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (sectionGreenSelected% actualRRHorizontalOriginalPrimeAwayCoordinatesAtChart)
      C hregular hdim q hq σ U hU e x W hAway hxW v =
        actualRRPrimeIdealPointFunctional C q σ x v := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  let s := (Algebra.TensorProduct.includeRight.toRingHom : S →+* ℂ ⊗[𝓞 K] S)
  let xS := IsOpenImmersion.lift u x.val (hxW.trans (Set.image_subset_range u W.1))
  let xU := xS ≫ Spec.map (CommRingCat.ofHom s) ≫ U.toScheme.isoSpec.inv
  have hxU : xU ≫ U.ι = x.val ≫ complexFibreι C σ := by
    rw [xU, Category.assoc, Category.assoc,
      ← (sectionGreenChart% actualRRHorizontalAffine_originalTensorChart_first) C U hU σ]
    simp only [xS, ← Category.assoc, IsOpenImmersion.lift_fac]
  let t := ((sectionGreenGenerator% actualRRHorizontalAffine_originalNativeBasis) C q U e ()).val
  let WI : (complexFibre C σ).affineOpens := ⟨u ''ᵁ W.1, W.2.image_of_isOpenImmersion u⟩
  let tA := ((u).appIso W.1).inv
    (((Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).presheaf.map (homOfLE le_top).op)
      ((Scheme.ΓSpecIso (CommRingCat.of (ℂ ⊗[𝓞 K] S))).inv (s t)))
  have heval : (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      (xU.app ⊤ (originalPointFunctionalLocalCoefficient Iq (immersionIdealInclusion iq) U e)) =
        cartierPointEquationEvaluation WI x.val hxW tA := by
    rw [actualRRPrimeNativeFrame_coefficient (C := C) (q := q) (U := U) (e := e)]
    unfold cartierPointEquationEvaluation
    simp [xU, xS, tA, WI, cartierPointLift, Scheme.Hom.comp_app,
      Scheme.Hom.appIso_hom', Scheme.Hom.appLE, ← Functor.map_comp,
      IsOpenImmersion.lift_fac, Scheme.ΓSpecIso, Category.assoc]
  have hv := originalPointFunctional_coordinate Iq (immersionIdealInclusion iq)
    (x.val ≫ complexFibreι C σ) U xU hxU e
    (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullbackComp x.val (complexFibreι C σ)).app Iq)).hom v)
  rw [heval] at hv
  have hn := (Scheme.Modules.pullbackComp x.val (complexFibreι C σ)).hom.naturality
    (immersionIdealInclusion iq)
  simpa only [sectionGreenSelected% actualRRHorizontalOriginalPrimeAwayCoordinatesAtChart,
    sectionGreenAway% actualRRHorizontalAffine_originalArithmeticPointCoordinatesAt,
    sectionGreenFibre% actualRRArithmeticFibreCoordinate_receiver,
    actualRRPrimeIdealPointFunctional, sectionGreenMetric% actualRRUnitPointGreenDatum,
    LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, smul_eq_mul,
    Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp, ConcreteCategory.comp_apply,
    ← hn, originalPullbackUnitIso_comp, Category.assoc] using hv.symm
end OriginalIdealFunctional


section CanonicalPositivePoint
variable (q : ((sectionGreenLines% actualRRPrime) C)) (σ : K →+* ℂ) (x : ComplexRationalPoint C σ)
local notation "Iq" => (sectionGreenLines% actualRRPrimeNegative) C q
local notation "Pq" => (sectionGreenLines% actualRRPrimePositive) C hregular hdim q
local notation "hIq" => (sectionGreenLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim q
local notation "hPq" => (sectionGreenLines% actualRRPrimePositive_locallyRankOne) C hregular hdim q
local notation "sq" => (sectionGreenOriginal% actualRRPrimeSingletonCanonicalSection) C hregular hdim q
local notation "word" => (sectionGreenZero% positiveZeroWordIso) C hregular hdim q
local notation "eval" => (sectionGreenLines% actualRRPrimeNegativePositiveIso) C hregular hdim q
local notation "F" => Scheme.Modules.pullback (complexFibreι C σ) ⋙
  Scheme.Modules.pullback x.val ⋙ moduleSpecΓFunctor (R := CommRingCat.of ℂ)
local notation "eU" => ((sectionGreenMetric% actualRRUnitPointGreenDatum) C σ x).coordinate

/-- The coordinate forced by the ORIGINAL inverse pairing sends the actual
canonical positive section to one, when the negative coordinate is its
literal ideal inclusion. The displayed premise is discharged below from
the already selected arithmetic chart, never exposed by the degree theorem. -/
private theorem actualRRPrimePositiveSection_coordinate
    (eI : GeometricComplexPointFibre (complexLine C σ Iq) x.val ≃ₗ[ℂ] ℂ)
    (hI : ∀ v, eI v = actualRRPrimeIdealPointFunctional C q σ x v) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (sectionGreenTensor% actualRRPrimePositivePointCoordinates) C σ x hregular hdim q eI
      ((F).map (sq ≫ (word).hom) ((eU).symm 1)) = 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let eP := Classical.choice (geometricFibre_nonempty_linearEquiv (complexLine C σ Pq)
    (pullback_locallyRankOne (complexFibreι C σ) Pq hPq) x.val)
  let T := (sectionGreenTensor% actualRRArithmeticTensorFibreEquiv) C σ x Iq Pq hIq hPq eI eP
  let T₀ := (sectionGreenTensor% actualRRArithmeticTensorFibreEquiv) C σ x Iq One hIq
    (locallyRankOne_unit C.X) eI eU
  let v := (F).map (sheafTensorRightUnitIso Iq).inv (eI.symm 1)
  have hv : T₀ v = eI.symm 1 ⊗ₜ[ℂ] (eU).symm 1 := by
    apply ((TensorProduct.congr eI eU).trans (TensorProduct.lid ℂ ℂ)).injective
    simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul, one_smul]
    change (sectionGreenTensor% actualRRArithmeticTensorPointCoordinates) C σ x Iq One
      hIq (locallyRankOne_unit C.X) eI eU v = 1
    rw [actualRRLiteralTensorPointCoordinates_rightUnit]
    simp only [v, Functor.comp_map, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      Iso.inv_hom_id, Functor.map_id, ModuleCat.id_apply, LinearEquiv.apply_symm_apply]
  have hn := actualRRArithmeticTensorFibre_natural C σ x Iq One Iq Pq hIq
    (locallyRankOne_unit C.X) hIq hPq eI eU eI eP (𝟙 Iq) (sq ≫ (word).hom) v
  change T ((F).map (sheafTensorMap (𝟙 Iq) (sq ≫ (word).hom)) v) =
    TensorProduct.map ((F).map (𝟙 Iq)).hom ((F).map (sq ≫ (word).hom)).hom (T₀ v) at hn
  rw [hv, TensorProduct.map_tmul, Functor.map_id, ModuleCat.id_apply] at hn
  have hc := congrArg (fun a => eU ((F).map a (eI.symm 1)))
    (actualRRPrimeSingletonCanonicalSection_contraction C hregular hdim q)
  have hc' : eU ((F).map (eval).hom
      ((F).map (sheafTensorMap (𝟙 Iq) (sq ≫ (word).hom)) v)) = 1 := by
    have hvalue : eU ((F).map (immersionIdealInclusion
        ((sectionGreenLines% actualRRPrimeImmersion) C q)) (eI.symm 1)) = 1 := by
      change actualRRPrimeIdealPointFunctional C q σ x (eI.symm 1) = 1
      rw [← hI, LinearEquiv.apply_symm_apply]
    rw [hvalue] at hc
    simpa only [Functor.map_comp, ConcreteCategory.comp_apply, v] using hc
  change eU ((F).map (eval).hom
    (T.symm (eI.symm 1 ⊗ₜ[ℂ] (F).map (sq ≫ (word).hom) ((eU).symm 1)))) = 1
  rw [← hn, LinearEquiv.symm_apply_apply]
  exact hc'
end CanonicalPositivePoint

section ActualHorizontalSection
variable (p q : ((sectionGreenLines% actualRRPrime) C)) (hp : (C.f p.1).asIdeal = ⊥) (hpq : p ≠ q) (σ : K →+* ℂ)
local notation "E" => (sectionGreenLines% actualRRHorizontalCartier) C hregular hdim p hp
local instance : IsIntegral (E).D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C p
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local notation "x[" j "]" => primeHorizontalOriginalPoint C E σ j
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
local notation "dI[" j "]" => (sectionGreenMetric% actualRRPrimeNegativePointGreenDatum)
  C hregular hdim σ hSmooth P A hConnected q x[j]
local notation "Dq" => finitePrime Prime (InfinitePlace K) q
local notation "dN[" j "]" => (sectionGreenMetric% actualRRFiniteSheafListPointGreenDatum)
  C hregular hdim σ hSmooth P A hConnected Dq.1 Dq.1.support.toList x[j]

private theorem actualRRHorizontalSection_negativeCoordinate (j : J)
    (v : GeometricComplexPointFibre (complexLine C σ
      ((sectionGreenLines% actualRRPrimeNegative) C q)) x[j].val) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    dI[j].coordinate v = actualRRPrimeIdealPointFunctional C q σ x[j] v := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  by_cases hq : (C.f q.1).asIdeal = ⊥
  · let Q := (sectionGreenLines% actualRRHorizontalCartier) C hregular hdim q hq
    letI : IsIntegral Q.D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C q
    letI : Field (primeHorizontalGenericField C Q) := primeHorizontalGenericField_field C Q
    letI : FiniteDimensional K (primeHorizontalGenericField C Q) := primeHorizontalGenericField_finite C Q
    letI : Algebra.IsSeparable K (primeHorizontalGenericField C Q) := primeHorizontalGenericField_separable C Q
    have hAway (b : primeHorizontalPointIndex K (primeHorizontalGenericField C Q)) :
        primeHorizontalOriginalPoint C Q σ b ≠ x[j] :=
      (actualRRDistinctHorizontalPrimePoints_ne C hregular hdim p q hp hq hpq σ j b).symm
    have hnone : ¬ ∃ k : Fin (primeHorizontalOrderedPoints C Q σ).length,
        (primeHorizontalOrderedPoints C Q σ)[k] = x[j] := by
      rintro ⟨k, hk⟩
      obtain ⟨b, hb⟩ := List.mem_ofFn.mp (List.get_mem (primeHorizontalOrderedPoints C Q σ) k)
      exact hAway _ (hb.trans hk)
    simp only [sectionGreenMetric% actualRRPrimeNegativePointGreenDatum, dif_pos hq,
      sectionGreenMetric% actualRRHorizontalNegativePointGreenDatum, dif_neg hnone]
    unfold sectionGreenSelected% actualRRHorizontalOriginalPrimeAwayCoordinates
    dsimp only
    apply actualRRPrimeAwayCoordinate_inclusion
  · simp only [sectionGreenMetric% actualRRPrimeNegativePointGreenDatum, dif_neg hq,
      sectionGreenMetric% actualRRVerticalNegativePointGreenDatum,
      sectionGreenVertical% actualRRVerticalComplexUnitIso,
      sectionGreenVertical% actualRRVerticalComplexUnitMap,
      actualRRPrimeIdealPointFunctional, sectionGreenMetric% actualRRUnitPointGreenDatum,
      Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp, ConcreteCategory.comp_apply]

/-- This is the actual positive singleton coordinate, retaining its power
unit and its list unit. No vector or metric is chosen by this statement. -/
theorem actualRRHorizontalPrimeSection_coordinate (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    dN[j].coordinate
      (actualRRHorizontalPrimeSectionFibreVector C hregular hdim p q hp σ j) = 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let F := Scheme.Modules.pullback (complexFibreι C σ) ⋙
    Scheme.Modules.pullback x[j].val ⋙ moduleSpecΓFunctor (R := CommRingCat.of ℂ)
  let sq := (sectionGreenOriginal% actualRRPrimeSingletonCanonicalSection) C hregular hdim q
  let word := (sectionGreenZero% positiveZeroWordIso) C hregular hdim q
  let eU := ((sectionGreenMetric% actualRRUnitPointGreenDatum) C σ x[j]).coordinate
  have hpos := actualRRPrimePositiveSection_coordinate C hregular hdim q σ x[j]
    dI[j].coordinate (actualRRHorizontalSection_negativeCoordinate
      C hregular hdim p q hp hpq σ hSmooth P A hConnected j)
  simpa only [finitePrime, includeFinite, Finsupp.support_single_ne_zero,
    Finset.toList_singleton, Finsupp.single_eq_same,
    sectionGreenMetric% actualRRFiniteSheafListPointGreenDatum,
    sectionGreenMetric% actualRRIntegerPrimePointGreenDatum,
    sectionGreenMetric% actualRRPrimePowerPointGreenDatum,
    sectionGreenMetric% actualRRTensorPointGreenDatum,
    sectionGreenMetric% actualRRPrimePositivePointGreenDatum,
    sectionGreenTensor% actualRRArithmeticTensorPointCoordinates,
    actualRRLiteralTensorPointCoordinates_rightUnit,
    actualRRHorizontalPrimeSectionFibreVector, actualRRHorizontalPrimeSectionFibreMap,
    sectionGreenZero% positiveZeroWordIso, sectionGreenOriginal% actualRRPrimeSingletonWordIso,
    Functor.map_comp, Functor.mapIso_hom, Iso.trans_hom, ConcreteCategory.comp_apply,
    F, word, sq, eU] using hpos

/-- The actual section norm is the retained negative-prime Green coefficient:
all original off-support factors for a horizontal prime, and one for a vertical
prime. In particular the canonical arithmetic determinant is NOT inserted here. -/
theorem actualRRHorizontalPrimeSection_fibre_norm (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRFiniteSheafListPointNorm C hregular hdim σ hSmooth P A hConnected
      Dq.1 Dq.1.support.toList x[j]
      (actualRRHorizontalPrimeSectionFibreVector C hregular hdim p q hp σ j) =
        dI[j].coefficient := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← actualRRHorizontalPrimeSectionMetricScalar_norm
    C hregular hdim p q hp σ hSmooth P A hConnected j]
  unfold actualRRHorizontalPrimeSectionMetricScalar
  rw [actualRRHorizontalPrimeSection_coordinate C hregular hdim p q hp hpq σ
    hSmooth P A hConnected j]
  have hc : dN[j].coefficient = (dI[j].coefficient)⁻¹ := by
    simp only [finitePrime, includeFinite, Finsupp.support_single_ne_zero,
      Finset.toList_singleton, Finsupp.single_eq_same,
      sectionGreenMetric% actualRRFiniteSheafListPointGreenDatum,
      sectionGreenMetric% actualRRIntegerPrimePointGreenDatum,
      sectionGreenMetric% actualRRPrimePowerPointGreenDatum,
      sectionGreenMetric% actualRRTensorPointGreenDatum,
      sectionGreenMetric% actualRRPrimePositivePointGreenDatum,
      sectionGreenMetric% actualRRUnitPointGreenDatum, mul_one]
  rw [hc, Complex.ofReal_inv, one_div, inv_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (dI[j].coefficient_pos)]
end ActualHorizontalSection


section GreenLogReadback
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (p q : ((sectionGreenLines% actualRRPrime) C)) (hp : (C.f p.1).asIdeal = ⊥) (hpq : p ≠ q)
local notation "E" => (sectionGreenLines% actualRRHorizontalCartier) C hregular hdim p hp
local instance : IsIntegral (E).D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C p
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local instance : Fintype J := Fintype.ofFinite J
local notation "Dq" => finitePrime Prime (InfinitePlace K) q

/-- Only the existing List.ofFn enumeration is read back; no new order is chosen. -/
private theorem originalHorizontalSupport_sum
    (T : RelEffCartierDivisor C.f) [IsIntegral T.D] (σ : K →+* ℂ)
    (f : ComplexRationalPoint C σ → ℝ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra K ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  σ.toAlgebra
    letI : Field (primeHorizontalGenericField C T) := primeHorizontalGenericField_field C T
    letI : FiniteDimensional K (primeHorizontalGenericField C T) := primeHorizontalGenericField_finite C T
    letI : Algebra.IsSeparable K (primeHorizontalGenericField C T) := primeHorizontalGenericField_separable C T
    letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C T)) := Fintype.ofFinite _
    (∑ j : primeHorizontalPointIndex K (primeHorizontalGenericField C T),
      f (primeHorizontalOriginalPoint C T σ j)) =
      ((primeHorizontalOrderedPoints C T σ).map f).sum := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Field (primeHorizontalGenericField C T) := primeHorizontalGenericField_field C T
  letI : FiniteDimensional K (primeHorizontalGenericField C T) := primeHorizontalGenericField_finite C T
  letI : Algebra.IsSeparable K (primeHorizontalGenericField C T) := primeHorizontalGenericField_separable C T
  let J := primeHorizontalPointIndex K (primeHorizontalGenericField C T)
  letI : Fintype J := Fintype.ofFinite J
  simp only [primeHorizontalOrderedPoints, List.map_ofFn, List.sum_ofFn]
  exact ((Fintype.equivFin J).symm.sum_comp (fun j => f (primeHorizontalOriginalPoint C T σ j))).symm

/-- The SAME actual singleton section norms give minus the I04 Green sum.
Off-diagonal disjointness was proved from the full meeting, and reciprocity
is used only to place the original two arguments in I04's stated order. -/
theorem actualRRHorizontalPrimeSection_log_norm_sum (w : InfinitePlace K) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra K ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  w.embedding.toAlgebra
    (∑ j : J, Real.log
      (actualRRFiniteSheafListPointNorm C hregular hdim w.embedding hSmooth
        (P w) (A w) (hConnected w) Dq.1 Dq.1.support.toList
        (primeHorizontalOriginalPoint C E w.embedding j)
        (actualRRHorizontalPrimeSectionFibreVector C hregular hdim p q hp w.embedding j))) =
      -actualRRPrimeGreenIntersection C hregular hdim hSmooth P A hConnected p q w := by
  letI : Algebra K ℂ := w.embedding.toAlgebra
  simp_rw [actualRRHorizontalPrimeSection_fibre_norm
    C hregular hdim p q hp hpq w.embedding hSmooth (P w) (A w) (hConnected w)]
  by_cases hq : (C.f q.1).asIdeal = ⊥
  · let Q := (sectionGreenLines% actualRRHorizontalCartier) C hregular hdim q hq
    letI : IsIntegral Q.D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C q
    letI : Field (primeHorizontalGenericField C Q) := primeHorizontalGenericField_field C Q
    letI : FiniteDimensional K (primeHorizontalGenericField C Q) := primeHorizontalGenericField_finite C Q
    letI : Algebra.IsSeparable K (primeHorizontalGenericField C Q) := primeHorizontalGenericField_separable C Q
    let JQ := primeHorizontalPointIndex K (primeHorizontalGenericField C Q)
    letI : Fintype JQ := Fintype.ofFinite JQ
    have hpoint (j : J) :
        Real.log (((sectionGreenMetric% actualRRPrimeNegativePointGreenDatum)
          C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) q
          (primeHorizontalOriginalPoint C E w.embedding j)).coefficient) =
        -((primeHorizontalOrderedPoints C Q w.embedding).map (fun y =>
          (complexFibreNormalizedLogPotential C w.embedding hSmooth (P w) (A w)
            (hConnected w) (primeHorizontalOriginalPoint C E w.embedding j) y).re)).sum := by
      let x := primeHorizontalOriginalPoint C E w.embedding j
      have hne (b : JQ) : x ≠ primeHorizontalOriginalPoint C Q w.embedding b :=
        actualRRDistinctHorizontalPrimePoints_ne C hregular hdim p q hp hq hpq w.embedding j b
      have hnone : ¬ ∃ k : Fin (primeHorizontalOrderedPoints C Q w.embedding).length,
          (primeHorizontalOrderedPoints C Q w.embedding)[k] = x := by
        rintro ⟨k, hk⟩
        obtain ⟨b, hb⟩ := List.mem_ofFn.mp
          (List.get_mem (primeHorizontalOrderedPoints C Q w.embedding) k)
        exact hne _ (hk.symm.trans hb.symm)
      simp only [sectionGreenMetric% actualRRPrimeNegativePointGreenDatum, dif_pos hq,
        sectionGreenMetric% actualRRHorizontalNegativePointGreenDatum, dif_neg hnone,
        sectionGreenAway% actualRRHorizontalAffine_allOriginalGreenProduct]
      have hlog (k : Fin (primeHorizontalOrderedPoints C Q w.embedding).length) :
          Real.log (complexFibreMultiplicativeGreen C w.embedding hSmooth
            (P w) (A w) (hConnected w) (primeHorizontalOrderedPoints C Q w.embedding)[k] x) =
          -(complexFibreNormalizedLogPotential C w.embedding hSmooth (P w) (A w)
            (hConnected w) x (primeHorizontalOrderedPoints C Q w.embedding)[k]).re := by
        have hk : x ≠ (primeHorizontalOrderedPoints C Q w.embedding)[k] := by
          intro hx
          exact hnone ⟨k, hx.symm⟩
        rw [complexFibreMultiplicativeGreen_apply_of_ne C w.embedding hSmooth
          (P w) (A w) (hConnected w) _ x hk, Real.log_exp,
          complexFibreNormalizedLogPotential_reciprocity C w.embedding hSmooth
            (P w) (A w) (hConnected w) _ x hk.symm]
      rw [Real.log_prod (fun k _ => ne_of_gt
        (complexFibreMultiplicativeGreen_pos C w.embedding hSmooth
          (P w) (A w) (hConnected w) _ x (fun hx => hnone ⟨k, hx.symm⟩)))]
      simp_rw [hlog]
      rw [Finset.sum_neg_distrib]
      congr 1
      simp only [primeHorizontalOrderedPoints, List.length_ofFn, List.getElem_ofFn,
        List.map_ofFn, List.sum_ofFn]
    simp_rw [hpoint]
    rw [Finset.sum_neg_distrib]
    rw [originalHorizontalSupport_sum C E w.embedding]
    simp only [actualRRPrimeGreenIntersection, dif_pos hp, dif_pos hq]
  · simp only [sectionGreenMetric% actualRRPrimeNegativePointGreenDatum, dif_neg hq,
      sectionGreenMetric% actualRRVerticalNegativePointGreenDatum, Real.log_one,
      Finset.sum_const_zero, actualRRPrimeGreenIntersection, dif_pos hp, dif_neg hq, neg_zero]
end GreenLogReadback
end ArithCoh.Faltings.RiemannRochConstruction
