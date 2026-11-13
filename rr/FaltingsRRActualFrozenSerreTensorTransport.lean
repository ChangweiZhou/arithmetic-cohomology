import FaltingsRRActualFrozenSerrePointFrame
import FaltingsRROriginalAdjunctionPointReceiver
import RequestProject.SerreLambda.SheafTensorSectionCore

/-! SOURCE ONLY / UNCOMPILED. The particular canonical/inverse-frame tensor
transport needed for the original point residue. The private calculations
below apply the existing pullback-adjunction unit and Gamma tensor formulas;
they do not choose an isometry, a point scalar, or a new monoidal structure. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization ArithCoh.DRR.Divisor
open scoped Classical TensorProduct

namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Restricting the original tensor unit is the tensor of the two original
restriction maps. This is the sheafification unit's naturality, not a claim
that all tensor-sheaf sections are globally pure. -/
private theorem frozenTensorSection_restrict {X : Scheme.{0}} (M N : X.Modules)
    {U V : X.Opens} (h : V ≤ U) (x : Γ(M,U)) (y : Γ(N,U)) :
    moduleRes (sheafTensor M N) h (sheafTensorSection M N U (x ⊗ₜ[Γ(X,U)] y)) =
      sheafTensorSection M N V
        (moduleRes M h x ⊗ₜ[Γ(X,V)] moduleRes N h y) := by
  exact (ConcreteCategory.congr_hom
    (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val N.val)).naturality
        (homOfLE h).op) (x ⊗ₜ[Γ(X,U)] y)).symm

/-- The already normalized original tensor pullback formula on an arbitrary
open is obtained by restricting to its original frame cover. -/
private theorem frozenOriginalTensor_unit {X Y : Scheme.{0}} (f : Y ⟶ X)
    {ι : Type} (U : ι → X.Opens) {M N : X.Modules}
    (A : ∀ i, ModuleTrivialOn M (U i)) (B : ∀ i, ModuleTrivialOn N (U i))
    (hU : (⨆ i,U i)=⊤) (W : X.Opens) (x : Γ(M,W)) (y : Γ(N,W)) :
    (originalTensorPullbackIso f U A B hU).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (sheafTensor M N)).app W
        (sheafTensorSection M N W (x ⊗ₜ[Γ(X,W)] y))) =
    sheafTensorSection ((Scheme.Modules.pullback f).obj M)
      ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ W)
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app W x) ⊗ₜ[Γ(Y,f ⁻¹ᵁ W)]
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app W y)) := by
  let H := sheafTensor ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N)
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨H.presheaf,H.isSheaf⟩
    (fun i => f ⁻¹ᵁ (W ⊓ U i)) (f ⁻¹ᵁ W)
    (fun i => homOfLE (f.preimage_mono inf_le_left)) ?_ _ _ (fun i => ?_)
  · intro z hz
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp
      (show f z ∈ ⨆ i,U i by rw [hU]; trivial)
    exact Opens.mem_iSup.mpr ⟨i,hz,hi⟩
  · have h := originalTensorPullbackIso_unit_tmul f U A B hU i
      (W ⊓ U i) inf_le_right (moduleRes M inf_le_left x) (moduleRes N inf_le_left y)
    simpa only [← app_moduleRes, frozenTensorSection_restrict, moduleRes,
      Scheme.Modules.pushforward_obj_presheaf_map, Functor.comp_map] using h

private theorem frozenLineTensor_unit {X Y : Scheme.{0}} (f : Y ⟶ X)
    (M N : X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (W : X.Opens) (x : Γ(M,W)) (y : Γ(N,W)) :
    (lineTensorPullbackIso f M N hM hN).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (sheafTensor M N)).app W
        (sheafTensorSection M N W (x ⊗ₜ[Γ(X,W)] y))) =
    sheafTensorSection ((Scheme.Modules.pullback f).obj M)
      ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ W)
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app W x) ⊗ₜ[Γ(Y,f ⁻¹ᵁ W)]
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app W y)) := by
  unfold lineTensorPullbackIso
  exact frozenOriginalTensor_unit f _ _ _ _ W x y

/-- Only the literal two pullback maps used below are compared: apply their
adjunction, then the original tensor unit extensionality. -/
private theorem frozenLineTensor_natural {X Y : Scheme.{0}} (f : Y ⟶ X)
    (M N M' N' : X.Modules)
    (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (hM' : LocallyRankOne M') (hN' : LocallyRankOne N')
    (a : M ⟶ M') (b : N ⟶ N') :
    (Scheme.Modules.pullback f).map (sheafTensorMap a b) ≫
        (lineTensorPullbackIso f M' N' hM' hN').hom =
      (lineTensorPullbackIso f M N hM hN).hom ≫
        sheafTensorMap ((Scheme.Modules.pullback f).map a)
          ((Scheme.Modules.pullback f).map b) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply sheafTensorSection_hom_ext
  intro W x y
  change (lineTensorPullbackIso f M' N' hM' hN').hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullback f).map (sheafTensorMap a b)).app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (sheafTensor M N)).app W
          (sheafTensorSection M N W (x ⊗ₜ[Γ(X,W)] y)))) = _
  rw [pullbackUnit_naturality, sheafTensorSection_map,
    frozenLineTensor_unit, frozenLineTensor_unit, sheafTensorSection_map,
    pullbackUnit_naturality, pullbackUnit_naturality]

/-- The existing affine Gamma comparison on a pure tensor, before either
factor is put in scalar coordinates. -/
private theorem frozenGammaTensor_natural {R : CommRingCat}
    (M N M' N' : (Spec R).Modules)
    [IsIso M.fromTildeΓ] [IsIso N.fromTildeΓ]
    [IsIso M'.fromTildeΓ] [IsIso N'.fromTildeΓ]
    (eM : (moduleSpecΓFunctor (R := R)).obj M ≃ₗ[R] R)
    (eN : (moduleSpecΓFunctor (R := R)).obj N ≃ₗ[R] R)
    (eM' : (moduleSpecΓFunctor (R := R)).obj M' ≃ₗ[R] R)
    (eN' : (moduleSpecΓFunctor (R := R)).obj N' ≃ₗ[R] R)
    (a : M ⟶ M') (b : N ⟶ N') :
    (moduleSpecΓFunctor (R := R)).map (sheafTensorMap a b) ≫
        (specGammaTensorIso M' N' eM' eN').hom =
      (specGammaTensorIso M N eM eN).hom ≫
        ModuleCat.ofHom (TensorProduct.map
          ((moduleSpecΓFunctor (R := R)).map a).hom
          ((moduleSpecΓFunctor (R := R)).map b).hom) := by
  apply (cancel_epi (specGammaTensorIso M N eM eN).inv).mp
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ModuleCat.hom_comp,
    LinearMap.comp_apply, specGammaTensorIso_inv_tmul,
    sheafTensorSection_map, specGammaTensorIso_section, TensorProduct.map_tmul]


local macro "frozenTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "frozenScalar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedTensorScalarReceiver
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

/-- The two already fixed pullbacks and affine Gamma map, on the particular
point carrier. All four scalar-coordinate equivalences cancel before this
identity; their only role is the existing affine tensor construction. -/
private theorem frozenArithmeticTensor_natural
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (q : ComplexRationalPoint C σ)
    (M N M' N' : C.X.Modules)
    (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (hM' : LocallyRankOne M') (hN' : LocallyRankOne N')
    (eM : GeometricComplexPointFibre (complexLine C σ M) q.val ≃ₗ[ℂ] ℂ)
    (eN : GeometricComplexPointFibre (complexLine C σ N) q.val ≃ₗ[ℂ] ℂ)
    (eM' : GeometricComplexPointFibre (complexLine C σ M') q.val ≃ₗ[ℂ] ℂ)
    (eN' : GeometricComplexPointFibre (complexLine C σ N') q.val ≃ₗ[ℂ] ℂ)
    (a : M ⟶ M') (b : N ⟶ N')
    (z : GeometricComplexPointFibre (complexLine C σ (sheafTensor M N)) q.val) :
    (frozenTensor% actualRRArithmeticTensorFibreEquiv)
        C σ q M' N' hM' hN' eM' eN'
        ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
          ((Scheme.Modules.pullback q.val).map
            ((Scheme.Modules.pullback (complexFibreι C σ)).map (sheafTensorMap a b))) z) =
      TensorProduct.map
        ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
          ((Scheme.Modules.pullback q.val).map
            ((Scheme.Modules.pullback (complexFibreι C σ)).map a))).hom
        ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
          ((Scheme.Modules.pullback q.val).map
            ((Scheme.Modules.pullback (complexFibreι C σ)).map b))).hom
        ((frozenTensor% actualRRArithmeticTensorFibreEquiv) C σ q M N hM hN eM eN z) := by
  let PB := Scheme.Modules.pullback (complexFibreι C σ)
  let Q := Scheme.Modules.pullback q.val
  let Γp := moduleSpecΓFunctor (R := CommRingCat.of ℂ)
  let F := Q.obj (PB.obj M)
  let G := Q.obj (PB.obj N)
  let F' := Q.obj (PB.obj M')
  let G' := Q.obj (PB.obj N')
  have hF : LocallyRankOne F := pullback_locallyRankOne q.val _
    (pullback_locallyRankOne (complexFibreι C σ) M hM)
  have hG : LocallyRankOne G := pullback_locallyRankOne q.val _
    (pullback_locallyRankOne (complexFibreι C σ) N hN)
  have hF' : LocallyRankOne F' := pullback_locallyRankOne q.val _
    (pullback_locallyRankOne (complexFibreι C σ) M' hM')
  have hG' : LocallyRankOne G' := pullback_locallyRankOne q.val _
    (pullback_locallyRankOne (complexFibreι C σ) N' hN')
  letI : IsIso F.fromTildeΓ := (frozenScalar% actualRRLocallyRankOneCounit_receiver) F hF
  letI : IsIso G.fromTildeΓ := (frozenScalar% actualRRLocallyRankOneCounit_receiver) G hG
  letI : IsIso F'.fromTildeΓ := (frozenScalar% actualRRLocallyRankOneCounit_receiver) F' hF'
  letI : IsIso G'.fromTildeΓ := (frozenScalar% actualRRLocallyRankOneCounit_receiver) G' hG'
  let e₁ := Q.mapIso (lineTensorPullbackIso (complexFibreι C σ) M N hM hN)
  let e₂ := lineTensorPullbackIso q.val (PB.obj M) (PB.obj N)
    (pullback_locallyRankOne _ _ hM) (pullback_locallyRankOne _ _ hN)
  let e₁' := Q.mapIso (lineTensorPullbackIso (complexFibreι C σ) M' N' hM' hN')
  let e₂' := lineTensorPullbackIso q.val (PB.obj M') (PB.obj N')
    (pullback_locallyRankOne _ _ hM') (pullback_locallyRankOne _ _ hN')
  have h₁ := congrArg Q.map
    (frozenLineTensor_natural (complexFibreι C σ)
      M N M' N' hM hN hM' hN' a b)
  simp only [Functor.map_comp] at h₁
  have h₂ := frozenLineTensor_natural q.val
    (PB.obj M) (PB.obj N) (PB.obj M') (PB.obj N')
    (pullback_locallyRankOne _ _ hM) (pullback_locallyRankOne _ _ hN)
    (pullback_locallyRankOne _ _ hM') (pullback_locallyRankOne _ _ hN')
    (PB.map a) (PB.map b)
  have h₁₂ : Q.map (PB.map (sheafTensorMap a b)) ≫ e₁'.hom ≫ e₂'.hom =
      e₁.hom ≫ e₂.hom ≫ sheafTensorMap (Q.map (PB.map a)) (Q.map (PB.map b)) := by
    rw [← Category.assoc,h₁,Category.assoc,h₂]
  have hΓ := frozenGammaTensor_natural F G F' G' eM eN eM' eN'
    (Q.map (PB.map a)) (Q.map (PB.map b))
  have hmap := congrArg Γp.map h₁₂
  simp only [Functor.map_comp] at hmap
  have hall : Γp.map (Q.map (PB.map (sheafTensorMap a b))) ≫
      Γp.map e₁'.hom ≫ Γp.map e₂'.hom ≫ (specGammaTensorIso F' G' eM' eN').hom =
      Γp.map e₁.hom ≫ Γp.map e₂.hom ≫ (specGammaTensorIso F G eM eN).hom ≫
        ModuleCat.ofHom (TensorProduct.map (Γp.map (Q.map (PB.map a))).hom
          (Γp.map (Q.map (PB.map b))).hom) := by
    rw [← Category.assoc,← Category.assoc,hmap,Category.assoc,Category.assoc,hΓ]
  simpa only [frozenTensor% actualRRArithmeticTensorFibreEquiv,
    frozenScalar% actualRRLiteralTensorPointCoordinates_receiver,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    Iso.trans_hom,Functor.mapIso_hom,Functor.map_comp,
    ModuleCat.hom_comp,LinearMap.comp_apply] using ConcreteCategory.congr_hom hall z

end ArithCoh.Faltings.RiemannRochConstruction

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open scoped Classical TensorProduct
local macro "greenResidueLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueDatum%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueSelected%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalSelectedSupportCoordinate
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResiduePoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalGreenUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueLocal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalLocalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueNodup%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedPoints_nodup)
local macro "frozenConeData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "rowCoordinateCorrection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenConeCorrection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (p : (greenResidueLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (greenResidueLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (greenResidueLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "I" => (greenResidueLines% actualRRPrimeNegative) C₀ p
local notation "Pp" => (greenResidueLines% actualRRPrimePositive) C₀ hregular hdim p
local notation "hPp" => (greenResidueLines% actualRRPrimePositive_locallyRankOne) C₀ hregular hdim p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "dI[" q "]" => (greenResidueDatum% actualRRPrimeNegativePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q
local notation "dP[" q "]" => (greenResidueDatum% actualRRPrimePositivePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q
local notation "q[" j "]" => (greenResidueOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j


variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((greenResidueLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "dG" => (greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
  (hConnected := hConnected)
local notation "UG" => (complexFibre C₀ w.embedding).basicOpen (dG).1
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local instance frozenGreenEmbeddingClosed : IsClosedImmersion iσ :=
  complexFibreProjectiveEmbedding_isClosedImmersion C₀ w.embedding
local notation "xj" => (q[j]).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
variable (k : C.regularImmersion.ι)
  (hk : complexProjectiveAmbientProjection (C.toProjectiveFlatRelativeCurve) w.embedding ((complexFibreProjectiveEmbedding (C.toProjectiveFlatRelativeCurve) w.embedding) ((q[j]).val (IsLocalRing.closedPoint (CommRingCat.of ℂ)))) ∈ C.regularImmersion.U k)
variable (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens) (hWG : W ≤ ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen (((greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
      (C := (C.toProjectiveFlatRelativeCurve)) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
      (hConnected := hConnected))).1))
  (hqW : Set.range (q[j]).val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))


local notation "B" => (Pσ).presheaf.stalk (iσ xj)
local notation "f" => actualRRFrozenOriginalStalkEquationsAt C hregular hdim w p hp j k hk
local notation "t" => actualRRFrozenGreenAmbientStalkLift
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW
local notation "tG" => actualRRFrozenGreenEquationGerm
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW


local notation "F" => actualRRFrozenAppendedStalkEquationsAt
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW
local notation "l" => actualRRFrozenPointLinearFamily C hregular hdim w p hp j


open CategoryTheory.Abelian ArithCoh.Faltings.RRExtraEquation
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "m" => IsLocalRing.maximalIdeal B
local notation "hl" => actualRRFrozenPointLinearFamily_regular C hregular hdim w p hp j
local notation "hlI" => actualRRFrozenPointLinearFamily_ideal C hregular hdim w p hp j
local notation "hF[" hW "]" => actualRRFrozenAppendedStalkEquationsAt_regular
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "hFI[" hW "]" => actualRRFrozenAppendedStalkEquationsAt_ideal
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "A[" hW "]" => actualRRFrozenPointEquationMatrixAt
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW


open CategoryTheory.Limits
local notation "R" => (Xσ).presheaf.stalk xj
local notation "ρ" => ((iσ).stalkMap xj).hom
local instance : Algebra B R := (ρ).toAlgebra
local notation "Res" => ModuleCat.restrictScalars ρ
local notation "J" => RingHom.ker ρ
local notation "hf" => actualRRFrozenOriginalStalkEquationsAt_regular
  C hregular hdim w p hp j k hk
local notation "hfJ" => actualRRFrozenOriginalStalkEquationsAt_ideal
  C hregular hdim w p hp j k hk
local notation "S" => actualRRFrozenCorrectionCartierRow C hregular hdim w p hp j
local notation "hS" => actualRRFrozenCorrectionCartierRow_shortExact C hregular hdim w p hp j
variable (hW : IsAffineOpen W)
local notation "T" => cartierRow F
local notation "hT" => cartierRow_shortExact F hF[hW]


open ArithCoh.Geom ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.OriginalAdjunctionTensorCover
local notation "i₀" => (frozenConeData% originalPointChart) C E w.embedding j₀
local notation "V" => originalTensorCover C (k,i₀)
local notation "qπ" => (q[j]).val ≫ complexFibreι C₀ w.embedding
local notation "N" => arithmeticNormalDeterminant C
local notation "O" => arithmeticAmbientCanonical C
local notation "ω" => omegaAdj C
local notation "Iinv" => lineInverse (immersionIdealSheaf (E).ι) (E).cartier
local notation "SI" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier
local notation "Fibre[" M "]" => GeometricComplexPointFibre (complexLine C₀ w.embedding M) (q[j]).val


local macro "frozenFrame%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenSerrePointFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
variable (omega_rel : (greenResidueLines% actualRRDivisor) C₀)
  (eCanonical : (greenResidueLines% actualRRDivisorSheaf)
    C₀ hregular hdim omega_rel ≅ omegaAdj C)
local notation "Nω" => (greenResidueLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "hNω" => (greenResidueLines% actualRRDivisorSheaf_locallyRankOne)
  C₀ hregular hdim omega_rel
local notation "dω" => (greenResidueDatum% actualRRFiniteSheafListPointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected
  omega_rel.1 omega_rel.1.support.toList (q[j])

/-- The genuine three-factor original S6 point frame is transported through
the SAME canonical presentation and SAME evaluation-normalized inverse map
used by the metric packet. This is an equality of actual point vectors, not
an isometry or a chosen scalar condition. -/
theorem actualRRFrozenSerreOriginalPointFrame_presentation :
    actualRRFrozenSerreOriginalPointFrame
      C hregular hdim hSmooth w P A hConnected p hp j k hk =
    actualRRHorizontalDirectGreenResidueVector
      C hregular hdim hSmooth w P A hConnected p hp omega_rel eCanonical (q[j])
      ((originalRROmegaPointFibreEquiv C w.embedding Nω eCanonical (q[j]).val).symm
        (actualRRFrozenSerreOriginalOmegaPoint C hregular hdim w p hp j k hk)) := by
  apply (actualRRHorizontalSerreWordPositivePointEquiv
    C hregular hdim w p hp omega_rel eCanonical (q[j])).injective
  apply ((greenResidueTensor% actualRRArithmeticTensorFibreEquiv)
    C₀ w.embedding (q[j]) Nω Pp hNω hPp (dω).coordinate (dP[q[j]]).coordinate).injective
  rw [actualRRHorizontalDirectGreenResidueVector,LinearEquiv.apply_symm_apply,
    actualRRCanonicalGreenTensorVector,LinearEquiv.apply_symm_apply]
  have ht := frozenArithmeticTensor_natural C₀ w.embedding (q[j])
    ω Iinv Nω Pp (omegaAdj_locallyRankOne C)
    (lineInverse_locallyRankOne (immersionIdealSheaf (E).ι) (E).cartier) hNω hPp
    ((frozenFrame% frozenSerreOmegaAuxiliaryCoordinate) C hregular hdim w p hp j)
    ((frozenFrame% frozenSerreInverseAuxiliaryCoordinate) C hregular hdim w p hp j)
    (dω).coordinate (dP[q[j]]).coordinate eCanonical.inv
    (actualRRHorizontalInverseFixedPositiveIso C hregular hdim p hp).hom
    (actualRRFrozenSerreOriginalPointFrame
      C hregular hdim hSmooth w P A hConnected p hp j k hk)
  simpa only [actualRRHorizontalSerreWordPositivePointEquiv,
    actualRRHorizontalSerreWordPositiveIso,sheafTensorIso,
    actualRRFrozenSerreOriginalPointFrame,LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul,actualRRFrozenSerreInverseIdealPoint,
    originalRROmegaPointFibreEquiv,Functor.mapIso_hom,Functor.mapIso_inv,
    Iso.toLinearEquiv_symm,Iso.toLinearEquiv_apply,
    LinearEquiv.apply_symm_apply] using ht

end ArithCoh.Faltings.RiemannRochConstruction
