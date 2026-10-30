import FaltingsRRActualResidueNormalCovariance

/-! Actual restriction compatibility of the intrinsic original coefficient/J
residue. Immediate consumer: global original residue H0/trace-dual lattice
descent,then finite norm in intrinsic arithmetic-surface Faltings–RR. Narrow
arithmetic restriction bodies from checked Jorgenson normalization closure. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.Archimedean ArithCoh.Curves ArithCoh.DRR.Divisor
open ArithCoh.Faltings.Calculus
open ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace ResidueRestriction
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
local notation "P" => space (𝓞 K) C.dimension
local notation "π" => structureMap (𝓞 K) C.dimension
private theorem ambient_pmap_D {W W' : (P).Opens} (hWW : W' ≤ W) (x : Γ(P, W)) :
    letI := ambientAlgebra C W
    letI := ambientAlgebra C W'
    AnthropicKaehlerSmoothBasis.pmap π hWW (KaehlerDifferential.D (𝓞 K) Γ(P, W) x) =
      KaehlerDifferential.D (𝓞 K) Γ(P, W') (resO hWW x) := by
  letI := ambientAlgebra C W
  letI := ambientAlgebra C W'
  letI : Algebra Γ(P, W) Γ(P, W') := (resO hWW).toAlgebra
  letI : IsScalarTower (𝓞 K) Γ(P, W) Γ(P, W') :=
    IsScalarTower.of_algebraMap_eq fun a =>
      AnthropicKaehlerSmoothBasis.algebraMap_sections_eq π hWW a
  change KaehlerDifferential.map (𝓞 K) (𝓞 K) Γ(P, W) Γ(P, W')
    (KaehlerDifferential.D (𝓞 K) Γ(P, W) x) = _
  rw [KaehlerDifferential.map_D]
  rfl

private theorem atlasEquationFamilyOn_restrict (j : C.regularImmersion.ι) {W W' : (P).Opens}
    (hWW : W' ≤ W) (hj : W ≤ C.regularImmersion.U j) (b : Fin C.codimension) :
    residueAtlasEquationFamilyOn C j (hWW.trans hj) b =
      resO hWW (residueAtlasEquationFamilyOn C j hj b) := by
  change resO (hWW.trans hj) _ = resO hWW (resO hj _)
  rw [resO_resO]

private theorem ambientVol_restrict (a : Fin (C.dimension + 1)) {W W' : (P).Opens} (hWW : W' ≤ W)
    (ha : W ≤ standardOpen (𝓞 K) C.dimension a)
    (v : Fin C.dimension → (letI := ambientAlgebra C W; KaehlerDifferential (𝓞 K) Γ(P, W))) :
    letI := ambientAlgebra C W
    letI := ambientAlgebra C W'
    resO hWW (ambientVol C a ha (exteriorPower.ιMulti Γ(P, W) C.dimension v)) =
      ambientVol C a (hWW.trans ha) (exteriorPower.ιMulti Γ(P, W') C.dimension
        (fun i => AnthropicKaehlerSmoothBasis.pmap π hWW (v i))) := by
  letI := ambientAlgebra C W
  letI := ambientAlgebra C W'
  rw [ambientVol_ιMulti, ambientVol_ιMulti]
  have h := projectiveSignedExteriorCoordinate_restrict (𝓞 K) C.dimension a ha hWW
    (exteriorPower.ιMulti Γ(P, W) C.dimension (fun i => (π).kaehlerToSections W (v i)))
  refine h.symm.trans ?_
  congr 1
  refine (PresheafOfModules.exteriorPower_map_ιMulti C.dimension _ (homOfLE hWW).op _).trans ?_
  congr 1
  funext i
  exact AnthropicKaehlerSmoothBasis.res_toSh π hWW (v i)

/-- **Restriction compatibility** of the arithmetic Jacobian. -/
private theorem ambientJacobian_restrict (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1))
    {W W' : (P).Opens} (hWW : W' ≤ W) (hj : W ≤ C.regularImmersion.U j)
    (ha : W ≤ standardOpen (𝓞 K) C.dimension a) (r : Γ(P, W)) :
    resO hWW (ambientJacobian C j a hj ha r) =
      ambientJacobian C j a (hWW.trans hj) (hWW.trans ha) (resO hWW r) := by
  letI := ambientAlgebra C W
  letI := ambientAlgebra C W'
  simp only [ambientJacobian, jacobianDerivation_apply, jacobianWedge,
    AlternatingMap.curryLeft_apply_apply, wedgeAlt_apply]
  rw [ambientVol_restrict]
  congr 2
  funext i
  refine Fin.cases ?_ (fun k => ?_) (finCongr C.codimension_add_one.symm i)
  · simp only [Matrix.cons_val_zero]
    exact ambient_pmap_D C hWW r
  · simp only [Matrix.cons_val_succ]
    exact (ambient_pmap_D C hWW _).trans
      (congrArg _ (atlasEquationFamilyOn_restrict C j hWW hj k).symm)


variable (E : RelEffCartierDivisor C.f)

private theorem nativeIdeal_value (W : C.X.Opens) (z : Γ(immersionIdealSheaf E.ι,W)) :
    ((immersionIdealSectionsIso E.ι W).hom z : Γ(C.X,W)) =
      (immersionIdealInclusion E.ι).app W z := by
  have h : (immersionIdealSectionsIso E.ι W).hom ≫
      ModuleCat.ofHom (RingHom.ker (E.ι.app W).hom).subtype =
      (SheafOfModules.evaluation C.X.ringCatSheaf (op W)).map (immersionIdealInclusion E.ι) := by
    rw [← immersionIdealSectionsIso_inv_inclusion E.ι W,← Category.assoc,
      Iso.hom_inv_id,Category.id_comp]
  exact CategoryTheory.congr_fun h z

/-- The SAME original Cartier generator restricts as an actual ideal section. -/
theorem actualResidueCartierGenerator_restrict (k : actualResidueFrameIndex C)
    (W W' : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) (h : W' ≤ W) :
    (immersionIdealSheaf E.ι).presheaf.map (homOfLE h).op
      (actualResidueCartierGenerator C E k W hW) =
      actualResidueCartierGenerator C E k W' (h.trans hW) := by
  let A := ArithCoh.SerreLambda.lineInverseOriginalCoordinates
    (immersionIdealSheaf E.ι) E.cartier k.2.2
  apply (A.e W' ((h.trans hW).trans inf_le_right)).injective
  rw [A.res W W' (hW.trans inf_le_right) h]
  simp only [actualResidueCartierGenerator,A,LinearEquiv.apply_symm_apply,map_one]

/-- The SAME literal original Cartier scalar restricts without a unit factor. -/
theorem actualResidueCartierEquation_restrict (k : actualResidueFrameIndex C)
    (W W' : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) (h : W' ≤ W) :
    resO h (actualResidueCartierEquation C E k W hW) =
      actualResidueCartierEquation C E k W' (h.trans hW) := by
  rw [actualResidueCartierEquation_original_section,actualResidueCartierEquation_original_section]
  change resO h (((immersionIdealSectionsIso E.ι W).hom
    (actualResidueCartierGenerator C E k W hW)) : Γ(C.X,W)) =
    (((immersionIdealSectionsIso E.ι W').hom
      (actualResidueCartierGenerator C E k W' (h.trans hW))) : Γ(C.X,W'))
  rw [nativeIdeal_value,nativeIdeal_value,
    ← actualResidueCartierGenerator_restrict C E k W W' hW h]
  exact (PresheafOfModules.naturality_apply (immersionIdealInclusion E.ι).val
    (homOfLE h).op (actualResidueCartierGenerator C E k W hW)).symm

private theorem actualSchemeMap_restrict {S T : Scheme.{0}} (f : S ⟶ T)
    {W W' : T.Opens} (h : W' ≤ W) (r : Γ(T,W)) :
    f.app W' (resO h r) = resO (f.preimage_mono h) (f.app W r) := by
  exact ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) r

/-- The SAME signed geometric Jacobian restricts through the actual E map,
with independently chosen ambient Cartier lifts removed geometrically. -/
theorem actualHorizontalResidueJacobian_restrict (k : actualResidueFrameIndex C)
    (V V' : (P).affineOpens) (h : V'.1 ≤ V.1)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1) :
    resO ((E.ι ≫ C.embedding).preimage_mono h)
      (actualHorizontalResidueJacobian C E k V hV hj ha) =
    actualHorizontalResidueJacobian C E k V'
      ((C.embedding.preimage_mono h).trans hV) (h.trans hj) (h.trans ha) := by
  let t := actualResidueAmbientEquation C E k V hV
  let t' := actualResidueAmbientEquation C E k V' ((C.embedding.preimage_mono h).trans hV)
  have ht : C.embedding.app V'.1 t' = C.embedding.app V'.1 (resO h t) := by
    dsimp only [t,t']
    rw [actualResidueAmbientEquation_lifts,actualSchemeMap_restrict,
      actualResidueAmbientEquation_lifts,actualResidueCartierEquation_restrict]
  have hJ := actualResidueJacobian_lift_independent C k V' (h.trans hj) (h.trans ha)
    t' (resO h t) ht
  unfold actualHorizontalResidueJacobian
  change resO ((E.ι ≫ C.embedding).preimage_mono h)
    ((E.ι ≫ C.embedding).app V.1 (ambientJacobian C k.1 k.2.1 hj ha t)) =
    (E.ι ≫ C.embedding).app V'.1
      (ambientJacobian C k.1 k.2.1 (h.trans hj) (h.trans ha) t')
  rw [← actualSchemeMap_restrict (E.ι ≫ C.embedding) h,
    ambientJacobian_restrict C k.1 k.2.1 h hj ha]
  simp only [Scheme.Hom.comp_app,CommRingCat.hom_comp,RingHom.coe_comp,Function.comp_apply]
  exact congrArg (E.ι.app (C.embedding ⁻¹ᵁ V'.1)) hJ.symm

variable [IsIntegral E.D]
local instance : Algebra (𝓞 K) Γ(E.D,⊤) := coordinateAlgebra C.toProjectiveFlatRelativeCurve E
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

/-- The SAME rational Jacobian in the original generic field is unchanged
by actual affine restriction. -/
theorem actualHorizontalRationalResidueJacobian_restrict (k : actualResidueFrameIndex C)
    (V V' : (P).affineOpens) (h : V'.1 ≤ V.1)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V'.1)] :
    actualHorizontalRationalResidueJacobian C E k V'
      ((C.embedding.preimage_mono h).trans hV) (h.trans hj) (h.trans ha) =
    actualHorizontalRationalResidueJacobian C E k V hV hj ha := by
  unfold actualHorizontalRationalResidueJacobian
  rw [← actualHorizontalResidueJacobian_restrict C E k V V' h hV hj ha]
  exact actualHorizontalOpenToGeneric_restrict C E _ _ _ _

attribute [local irreducible] lineCoordinatesOfRestrictionIso

/-- Literal original coefficient/J residue commutes with actual sheaf
restriction to every nonempty smaller affine divisor open. -/
theorem actualHorizontalLocalJacobianResidue_restrict (k : actualResidueFrameIndex C)
    (V V' : (P).affineOpens) (h : V'.1 ≤ V.1)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V'.1)]
    (s : Γ(actualHorizontalResidueRestriction C E,(E.ι ≫ C.embedding) ⁻¹ᵁ V.1)) :
    actualHorizontalLocalJacobianResidue C E k V'
      ((C.embedding.preimage_mono h).trans hV) (h.trans hj) (h.trans ha)
      ((actualHorizontalResidueRestriction C E).presheaf.map
        (homOfLE ((E.ι ≫ C.embedding).preimage_mono h)).op s) =
    actualHorizontalLocalJacobianResidue C E k V hV hj ha s := by
  unfold actualHorizontalLocalJacobianResidue
  rw [actualHorizontalRationalResidueJacobian_restrict C E k V V' h hV hj ha]
  congr 1
  exact actualHorizontalResidueGenericCoefficientOn_restrict C E k _ _ _ _ s

end ResidueRestriction
end ArithCoh.Faltings.RiemannRochConstruction
