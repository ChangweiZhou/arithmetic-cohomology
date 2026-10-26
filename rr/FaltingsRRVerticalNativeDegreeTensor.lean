import FaltingsRRActualVerticalGeometricDegree
import RequestProject.RelativeCanonical.PullbackLocalFramesCore

/-! SOURCE ONLY / UNCOMPILED. Additivity of the independently defined native
finite-zero-scheme degree. The proof applies the TWO SAME original zero
schemes of L's common twisted sections to Lm tensor G. This is a concrete
application of the accepted Cartier insertion recurrence, not a degree or RR
additivity hypothesis and not a redefinition by Euler characteristic. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.Projective ArithCoh.Geom ArithCoh.TwistGeneration
open ArithCoh.DRR.HorizontalIteration ArithCoh.SheafCoh
open scoped Classical
local macro "nativeDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)
  (p : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (hp : (C.f p.1).asIdeal ≠ ⊥)
local notation "V" => (nativeDegree% actualRRNativeVerticalScheme) C p hp
local notation "v" => (nativeDegree% actualRRVerticalPlace) C p hp
local notation "hx" => (nativeDegree% actualRRVerticalPlace_image) C p hp

/-- The geometric degree is unchanged by an actual native sheaf isomorphism. -/
theorem actualRRNativeLineDegree_iso
    (F G : V.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    (e : F ≅ G) :
    (nativeDegree% actualRRNativeLineDegree) C p hp F hF =
      (nativeDegree% actualRRNativeLineDegree) C p hp G hG := by
  rw [← (nativeDegree% actualRRNativeLineDegree_euler) C p hp F hF,
    ← (nativeDegree% actualRRNativeLineDegree_euler) C p hp G hG,
    (nativeDegree% actualRRNativeEuler_iso) C p hp F G hF hG e]

theorem actualRRNativeLineDegree_unit :
    (nativeDegree% actualRRNativeLineDegree) C p hp
      (SheafOfModules.unit V.ringCatSheaf) (originalUnit_locallyRankOne V) = 0 := by
  rw [← (nativeDegree% actualRRNativeLineDegree_euler)]
  exact sub_self _

/-- The actual L zero schemes give the Euler increment after tensoring by G.
The finite restriction dimension is independent of G by the already proved
finite affine Cartier insertion degree theorem. -/
theorem actualRRNativeLineDegree_tensor_euler
    (L G : V.Modules) (hL : LocallyRankOne L) (hG : LocallyRankOne G) :
    originalVerticalComponent_anyLine_eulerDimension C p v hx
      (sheafTensor L G) (sheafTensor_locallyRankOne L G hL hG) -
    originalVerticalComponent_anyLine_eulerDimension C p v hx G hG =
      (nativeDegree% actualRRNativeLineDegree) C p hp L hL := by
  classical
  let V := (nativeDegree% actualRRNativeVerticalScheme) C p hp
  let v := (nativeDegree% actualRRVerticalPlace) C p hp
  let hx := (nativeDegree% actualRRVerticalPlace_image) C p hp
  let O := SheafOfModules.unit V.ringCatSheaf
  let b := originalVerticalComponent_projectiveEmbedding C p v hx
  let hc := originalVerticalComponent_common_nonzero_twisted_sections C p v hx L hL
  let m := Classical.choose hc
  let hst := Classical.choose_spec hc m le_rfl
  let Lm := preimageProjectiveTwistedModule (𝓞 K) C.dimension b L m
  let Tm := preimageProjectiveTwistedModule (𝓞 K) C.dimension b O m
  let hLm := originalVerticalComponent_twistedLine_locallyRankOne C p v hx L hL m
  let hTm := originalVerticalComponent_twistedLine_locallyRankOne C p v hx O
    (originalUnit_locallyRankOne V) m
  let s : Γ(Lm, ⊤) := Classical.choose hst.1
  let t : Γ(Tm, ⊤) := Classical.choose hst.2
  let hs := Classical.choose_spec hst.1
  let ht := Classical.choose_spec hst.2
  let zs := originalVerticalComponent_section_exists_finiteRegularZeroScheme
    C p v hx Lm hLm s hs
  let zt := originalVerticalComponent_section_exists_finiteRegularZeroScheme
    C p v hx Tm hTm t ht
  let Us := Classical.choose zs
  let Ut := Classical.choose zt
  let As := Classical.choose (Classical.choose_spec zs)
  let At := Classical.choose (Classical.choose_spec zt)
  let Zs := finiteFrameSectionZeroScheme Lm Us As s
  let Zt := finiteFrameSectionZeroScheme Tm Ut At t
  let iS := finiteFrameSectionZeroImmersion Lm Us As s
  let iT := finiteFrameSectionZeroImmersion Tm Ut At t
  let f := originalVerticalComponentToResidueField C p v hx
  letI : IsClosedImmersion iS := finiteFrameSectionZeroImmersion_isClosed Lm Us As s
  letI : IsClosedImmersion iT := finiteFrameSectionZeroImmersion_isClosed Tm Ut At t
  letI : IsFinite (iS ≫ f) := (Classical.choose_spec (Classical.choose_spec zs)).1
  letI : IsFinite (iT ≫ f) := (Classical.choose_spec (Classical.choose_spec zt)).1
  letI : IsAffine Zs := isAffine_of_isAffineHom (iS ≫ f)
  letI : IsAffine Zt := isAffine_of_isAffineHom (iT ≫ f)
  letI : IsIntegral V := originalVerticalComponent_isIntegral C p v hx
  letI : V.IsSeparated := originalVerticalComponent_isSeparated C p v hx
  let g := (coordinatePowerCocycle (𝓞 K) C.dimension (m : ℤ)).comap b
  have hcover : (⨆ j, b ⁻¹ᵁ standardOpen (𝓞 K) C.dimension j) = ⊤ := by
    apply top_unique
    intro z _
    have hz : b z ∈ (⨆ j, standardOpen (𝓞 K) C.dimension j) := by
      rw [standardOpen_covers]
      trivial
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hz
    exact Opens.mem_iSup.mpr ⟨j,hj⟩
  let eTL : sheafTensor Tm L ≅ Lm :=
    sheafTensorIso (moduleChartUnitIso g hcover) (Iso.refl L) ≪≫
      moduleChartTensorIso g L hcover
  have hIs := nativeZeroIdeal_locallyRankOne Lm Us As s hLm hs
  have hIt := nativeZeroIdeal_locallyRankOne Tm Ut At t hTm ht
  let LG := sheafTensor L G
  let hLG := sheafTensor_locallyRankOne L G hL hG
  let LmG := sheafTensor Lm G
  let hLmG := sheafTensor_locallyRankOne Lm G hLm hG
  let eTLG : sheafTensor Tm LG ≅ LmG :=
    (tensorAssocLineIso Tm L G hTm hL hG).symm ≪≫
      sheafTensorIso eTL (Iso.refl G)
  let es : twistDown iS LmG ≅ G :=
    (twistDownIdealTensorIso iS LmG hLmG).symm ≪≫
      (tensorAssocLineIso (immersionIdealSheaf iS) Lm G hIs hLm hG).symm ≪≫
      sheafTensorIso
        (tensorCommLineIso (immersionIdealSheaf iS) Lm hIs hLm ≪≫
          lineNativeZeroIdealTensorIso Lm Us As s hLm hs) (Iso.refl G) ≪≫
      sheafTensorLeftUnitIso G
  let et : twistDown iT LmG ≅ LG :=
    (twistDownIdealTensorIso iT LmG hLmG).symm ≪≫
      sheafTensorIso (Iso.refl (immersionIdealSheaf iT)) eTLG.symm ≪≫
      (tensorAssocLineIso (immersionIdealSheaf iT) Tm LG hIt hTm hLG).symm ≪≫
      sheafTensorIso
        (tensorCommLineIso (immersionIdealSheaf iT) Tm hIt hTm ≪≫
          lineNativeZeroIdealTensorIso Tm Ut At t hTm ht) (Iso.refl LG) ≪≫
      sheafTensorLeftUnitIso LG
  have hsEuler := originalVerticalComponent_cartierAffineInsertion_euler_eq_degree
    C p v hx Zs iS hIs LmG hLmG
  have htEuler := originalVerticalComponent_cartierAffineInsertion_euler_eq_degree
    C p v hx Zt iT hIt LmG hLmG
  have hes := (nativeDegree% actualRRNativeEuler_iso) C p hp (twistDown iS LmG) G
    (locallyRankOne_twistDown iS LmG hIs hLmG) hG es
  have het := (nativeDegree% actualRRNativeEuler_iso) C p hp (twistDown iT LmG) LG
    (locallyRankOne_twistDown iT LmG hIt hLmG) hLG et
  have hsEuler' :
      originalVerticalComponent_anyLine_eulerDimension C p v hx LmG hLmG =
        originalVerticalComponent_anyLine_eulerDimension C p v hx G hG +
        (originalVerticalComponent_affineCycle_degree C p v hx Zs iS : ℤ) := by
    calc
      _ = originalVerticalComponent_anyLine_eulerDimension C p v hx
          (twistDown iS LmG) (locallyRankOne_twistDown iS LmG hIs hLmG) +
          (originalVerticalComponent_affineCycle_degree C p v hx Zs iS : ℤ) := hsEuler
      _ = _ := congrArg (fun n : ℤ => n +
        (originalVerticalComponent_affineCycle_degree C p v hx Zs iS : ℤ)) hes
  have htEuler' :
      originalVerticalComponent_anyLine_eulerDimension C p v hx LmG hLmG =
        originalVerticalComponent_anyLine_eulerDimension C p v hx LG hLG +
        (originalVerticalComponent_affineCycle_degree C p v hx Zt iT : ℤ) := by
    calc
      _ = originalVerticalComponent_anyLine_eulerDimension C p v hx
          (twistDown iT LmG) (locallyRankOne_twistDown iT LmG hIt hLmG) +
          (originalVerticalComponent_affineCycle_degree C p v hx Zt iT : ℤ) := htEuler
      _ = _ := congrArg (fun n : ℤ => n +
        (originalVerticalComponent_affineCycle_degree C p v hx Zt iT : ℤ)) het
  change originalVerticalComponent_anyLine_eulerDimension C p v hx LG hLG -
    originalVerticalComponent_anyLine_eulerDimension C p v hx G hG =
      (originalVerticalComponent_affineCycle_degree C p v hx Zs iS : ℤ) -
      (originalVerticalComponent_affineCycle_degree C p v hx Zt iT : ℤ)
  omega

/-- Tensor additivity for the independently defined actual native degree. -/
theorem actualRRNativeLineDegree_tensor
    (L G : V.Modules) (hL : LocallyRankOne L) (hG : LocallyRankOne G) :
    (nativeDegree% actualRRNativeLineDegree) C p hp (sheafTensor L G)
      (sheafTensor_locallyRankOne L G hL hG) =
    (nativeDegree% actualRRNativeLineDegree) C p hp L hL +
      (nativeDegree% actualRRNativeLineDegree) C p hp G hG := by
  have h := actualRRNativeLineDegree_tensor_euler C p hp L G hL hG
  have ht := (nativeDegree% actualRRNativeLineDegree_euler) C p hp
    (sheafTensor L G) (sheafTensor_locallyRankOne L G hL hG)
  have hg := (nativeDegree% actualRRNativeLineDegree_euler) C p hp G hG
  omega

end ArithCoh.Faltings.RiemannRochConstruction
