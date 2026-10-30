import FaltingsRRHorizontalTraceFrameCartierFactorPairing
import FaltingsRRHorizontalSectionGreen
import RequestProject.RelativeCanonical.LocalFramePullbackSection
import RequestProject.RelativeCanonical.GeometricComplexPointSectionCoordinates
import RequestProject.RelativeCanonical.CartierGeometricPointFrameChange

/-! Phase A3, (R3), frame-coordinate half (D): the dI coordinate of the point
value of the Cartier frame is the point value of the ratio `s / t'`. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.Archimedean ArithCoh.Geom
open scoped TensorProduct
local macro "cfrLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfrGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfrSelected%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalSelectedSupportCoordinate
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfrOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfrPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfrFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfrChart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalTensorChart
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfrGen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalOriginalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfrSection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRHorizontalSectionGreen
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfrResidue%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualCanonicalGreenResidueVector
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfrUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalGreenUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfrLocal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalLocalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCartierFrame

/-- The point coordinate of an arbitrary local frame `e` on the point value of a
section is the point evaluation of its `e`-coordinate. -/
theorem pointCoordinates_section {X : Scheme.{0}} (F : X.Modules) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (V : X.Opens) (hpV : Set.range (pU ≫ U.ι) ⊆ (V : Set X)) (s : Γ(F, V)) :
    geometricComplexPointFibreCoordinates F (pU ≫ U.ι) U pU rfl e
        (geometricComplexPointSection F (pU ≫ U.ι) V hpV s) =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        ((Spec (CommRingCat.of ℂ)).presheaf.map
          (homOfLE (show ⊤ ≤ (pU ≫ U.ι) ⁻¹ᵁ V from fun x _ => hpV ⟨x, rfl⟩)).op
          (pU.app (U.ι ⁻¹ᵁ V)
            (e.hom.app (U.ι ⁻¹ᵁ V) (F.presheaf.map (homOfLE (U.ι.image_preimage_le V)).op s)))) := by
  let p := pU ≫ U.ι
  let e' := pointPullbackFrameIso F p U pU rfl e
  let η := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F
  let htop : ⊤ ≤ p ⁻¹ᵁ V := fun x _ => hpV ⟨x, rfl⟩
  have he := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf e'.hom).naturality (homOfLE htop).op) (η.app V s)
  change geometricComplexUnitFibreIso.hom
    (e'.hom.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map
      (homOfLE htop).op (η.app V s))) = _
  rw [show e'.hom.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map
      (homOfLE htop).op (η.app V s)) = _ from he]
  have hl := localFramePullback_unit_section pU U.ι F e V s
  have hc : e'.hom.app (p ⁻¹ᵁ V) (η.app V s) =
      pU.app (U.ι ⁻¹ᵁ V)
        (e.hom.app (U.ι ⁻¹ᵁ V) (F.presheaf.map (homOfLE (U.ι.image_preimage_le V)).op s)) := by
    refine Eq.trans ?_ hl
    simp only [e', pointPullbackFrameIso, Scheme.Modules.pullbackCongr, Iso.trans_hom,
      Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso_refl, Iso.refl_hom,
      NatTrans.id_app, Category.id_comp]
    rfl
  change geometricComplexUnitFibreIso.hom
    ((Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE htop).op
      (e'.hom.app (p ⁻¹ᵁ V) (η.app V s))) = _
  rw [hc, geometricComplexUnitFibreIso_hom_apply]

/-- `pointCoordinates_section` for an arbitrary point factorization `pU ≫ U.ι = p`. -/
theorem pointCoordinates_section' {X : Scheme.{0}} (F : X.Modules) (U : X.Opens)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hp : pU ≫ U.ι = p)
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (V : X.Opens) (hpV : Set.range p ⊆ (V : Set X)) (s : Γ(F, V)) :
    geometricComplexPointFibreCoordinates F p U pU hp e
        (geometricComplexPointSection F p V hpV s) =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        ((Spec (CommRingCat.of ℂ)).presheaf.map
          (homOfLE (show ⊤ ≤ (pU ≫ U.ι) ⁻¹ᵁ V from fun x _ => by
            rw [hp]; exact hpV ⟨x, rfl⟩)).op
          (pU.app (U.ι ⁻¹ᵁ V)
            (e.hom.app (U.ι ⁻¹ᵁ V) (F.presheaf.map (homOfLE (U.ι.image_preimage_le V)).op s)))) := by
  subst hp
  exact pointCoordinates_section F U pU e V hpV s

/-- Point evaluation of a section through a complex point. -/
def ptEval {Y : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ Y) (W : Y.Opens)
    (h : Set.range p ⊆ (W : Set Y)) (f : Γ(Y, W)) : ℂ :=
  (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
    (p.appLE W ⊤ (fun x _ => h ⟨x, rfl⟩) f)

theorem ptEval_mul {Y : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ Y) (W : Y.Opens)
    (h : Set.range p ⊆ (W : Set Y)) (f g : Γ(Y, W)) :
    ptEval p W h (f * g) = ptEval p W h f * ptEval p W h g := by
  unfold ptEval
  rw [map_mul, map_mul]

theorem ptEval_res {Y : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ Y) {W W' : Y.Opens}
    (hWW : W' ≤ W) (h : Set.range p ⊆ (W : Set Y)) (h' : Set.range p ⊆ (W' : Set Y))
    (f : Γ(Y, W)) :
    ptEval p W' h' (Y.presheaf.map (homOfLE hWW).op f) = ptEval p W h f := by
  unfold ptEval
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE]

theorem ptEval_comp {Y Z : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ Y) (g : Y ⟶ Z)
    (V : Z.Opens) (h : Set.range (p ≫ g) ⊆ (V : Set Z))
    (h' : Set.range p ⊆ ((g ⁻¹ᵁ V : Y.Opens) : Set Y)) (f : Γ(Z, V)) :
    ptEval (p ≫ g) V h f = ptEval p (g ⁻¹ᵁ V) h' (g.app V f) := by
  unfold ptEval
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.comp_appLE]

theorem ptEval_top_map {Y : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ Y) (W : Y.Opens)
    (h : Set.range p ⊆ (W : Set Y)) (f : Γ(Y, W)) :
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      ((Spec (CommRingCat.of ℂ)).presheaf.map
        (homOfLE (show ⊤ ≤ p ⁻¹ᵁ W from fun x _ => h ⟨x, rfl⟩)).op (p.app W f)) =
      ptEval p W h f := by
  unfold ptEval
  rw [Scheme.Hom.appLE]
  rfl

/-- A structure-sheaf endomorphism is multiplication by its value at `1`. -/
theorem unitEnd_apply {Y : Scheme.{0}}
    (c : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ SheafOfModules.unit Y.ringCatSheaf)
    (O : Y.Opens) (a : Γ(Y, O)) :
    Scheme.Modules.Hom.app c O a = a * Y.presheaf.map (homOfLE le_top).op (Scheme.Modules.Hom.app c ⊤ (1 : Γ(Y, ⊤))) := by
  have h1 : Scheme.Modules.Hom.app c O a = a • Scheme.Modules.Hom.app c O (1 : Γ(Y, O)) := by
    rw [← Scheme.Modules.Hom.app_smul]
    congr 1
    exact (mul_one a).symm
  have h2 : Scheme.Modules.Hom.app c O (1 : Γ(Y, O)) =
      Y.presheaf.map (homOfLE le_top).op (Scheme.Modules.Hom.app c ⊤ (1 : Γ(Y, ⊤))) := by
    have := app_moduleRes c (le_top : O ≤ ⊤) (1 : Γ(Y, ⊤))
    rw [show moduleRes (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) (le_top : O ≤ ⊤)
      (1 : Γ(Y, ⊤)) = (1 : Γ(Y, O)) from map_one (Y.presheaf.map (homOfLE le_top).op).hom] at this
    exact this
  rw [h1, h2]
  rfl

theorem appLE_of_eq {A B : Scheme.{0}} {f g : A ⟶ B} (h : f = g) (U : B.Opens) (V : A.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (x : Γ(B, U)) :
    f.appLE U V e x = g.appLE U V (h ▸ e) x := by
  subst h; rfl

/-- **Frame ratio (generic).** For a local frame `e` of `I` on `U` whose inclusion
coefficient is `t`, and an open immersion chart `u` of `Y` over `U`, the section
`s` of `I` is `l₀ · tA` near the point on `Y` (`tA` = the chart image of `t`),
and its `e`-point coordinate is `l₀` at the point. -/
theorem frame_ratio {X Y T : Scheme.{0}} (ι : Y ⟶ X) (I : X.Modules)
    (incl : I ⟶ SheafOfModules.unit X.ringCatSheaf) (U : X.Opens)
    (e : I.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (t : Γ(U.toScheme, ⊤))
    (ht : Scheme.Modules.Hom.app (e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map incl ≫
      (Scheme.Modules.restrictUnitIso U.ι).hom) ⊤ (1 : Γ(U.toScheme, ⊤)) = t)
    (u : T ⟶ Y) [IsOpenImmersion u] (ψ : T ⟶ U.toScheme) (hψ : u ≫ ι = ψ ≫ U.ι)
    (W : T.Opens) (qS : Spec (CommRingCat.of ℂ) ⟶ T) (hqS : Set.range qS ⊆ (W : Set T))
    (V : X.Opens) (hV : Set.range ((qS ≫ u) ≫ ι) ⊆ (V : Set X)) (s : Γ(I, V))
    (O : Y.Opens) (hO : Set.range (qS ≫ u) ⊆ (O : Set Y))
    (hp : (qS ≫ ψ) ≫ U.ι = (qS ≫ u) ≫ ι) :
    ∃ (W₁ : Y.Opens) (h₁ : W₁ ≤ u ''ᵁ W) (h₁V : W₁ ≤ ι ⁻¹ᵁ V) (_ : W₁ ≤ O)
      (hq₁ : Set.range (qS ≫ u) ⊆ (W₁ : Set Y)) (l₀ : Γ(Y, W₁)),
      Y.presheaf.map (homOfLE h₁V).op (ι.app V (Scheme.Modules.Hom.app incl V s)) =
        l₀ * Y.presheaf.map (homOfLE h₁).op
          ((u.appIso W).inv (T.presheaf.map (homOfLE le_top).op (ψ.appTop t))) ∧
      geometricComplexPointFibreCoordinates I ((qS ≫ u) ≫ ι) U (qS ≫ ψ) hp e
          (geometricComplexPointSection I ((qS ≫ u) ≫ ι) V hV s) = ptEval (qS ≫ u) W₁ hq₁ l₀ := by
  let O' : U.toScheme.Opens := U.ι ⁻¹ᵁ V
  let y : Γ(I, U.ι ''ᵁ O') := I.presheaf.map (homOfLE (U.ι.image_preimage_le V)).op s
  let f : Γ(U.toScheme, O') := Scheme.Modules.Hom.app e.hom O' y
  let W' : T.Opens := W ⊓ ψ ⁻¹ᵁ O' ⊓ u ⁻¹ᵁ O
  have hW'ψ : W' ≤ ψ ⁻¹ᵁ O' := inf_le_left.trans inf_le_right
  have hW'W : W' ≤ W := inf_le_left.trans inf_le_left
  let l₀ : Γ(Y, u ''ᵁ W') := (u.appIso W').inv (T.presheaf.map (homOfLE hW'ψ).op (ψ.app O' f))
  have hpt : ∀ x, ((qS ≫ ψ) ≫ U.ι).base x ∈ V := fun x => by rw [hp]; exact hV ⟨x, rfl⟩
  have h₁V : u ''ᵁ W' ≤ ι ⁻¹ᵁ V := by
    rintro _ ⟨z, hz, rfl⟩
    show (u ≫ ι).base z ∈ V
    rw [hψ]
    exact hz.1.2
  have h₁O : u ''ᵁ W' ≤ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  have hq₁ : Set.range (qS ≫ u) ⊆ ((u ''ᵁ W' : Y.Opens) : Set Y) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨qS.base x, ⟨⟨hqS ⟨x, rfl⟩, hpt x⟩, hO ⟨x, rfl⟩⟩, rfl⟩
  have hqW' : Set.range qS ⊆ (W' : Set T) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨hqS ⟨x, rfl⟩, hpt x⟩, hO ⟨x, rfl⟩⟩
  refine ⟨u ''ᵁ W', u.image_mono hW'W, h₁V, h₁O, hq₁, l₀, ?_, ?_⟩
  · let c := e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map incl ≫
      (Scheme.Modules.restrictUnitIso U.ι).hom
    have hS1 : (U.ι.appIso O').hom (Scheme.Modules.Hom.app incl (U.ι ''ᵁ O') y) =
        f * U.toScheme.presheaf.map (homOfLE le_top).op t := by
      have h0 : (U.ι.appIso O').hom (Scheme.Modules.Hom.app incl (U.ι ''ᵁ O') y) =
          Scheme.Modules.Hom.app (e.hom ≫ c) O' y := by
        rw [show e.hom ≫ c = (Scheme.Modules.restrictFunctor U.ι).map incl ≫
          (Scheme.Modules.restrictUnitIso U.ι).hom from e.hom_inv_id_assoc _]
        rfl
      rw [h0, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, unitEnd_apply, ht]
    have hUι : U.ι.app V (Scheme.Modules.Hom.app incl V s) =
        (U.ι.appIso O').hom (Scheme.Modules.Hom.app incl (U.ι ''ᵁ O') y) := by
      have hn := app_moduleRes incl (U.ι.image_preimage_le V) s
      change Scheme.Modules.Hom.app incl (U.ι ''ᵁ O') y =
        X.presheaf.map (homOfLE (U.ι.image_preimage_le V)).op
          (Scheme.Modules.Hom.app incl V s) at hn
      rw [hn, Scheme.Hom.appIso_hom', ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE,
        Scheme.Hom.app_eq_appLE]
    apply (ConcreteCategory.bijective_of_isIso (u.appIso W').hom).1
    rw [map_mul, Iso.inv_hom_id_apply]
    have hT : (u.appIso W').hom (Y.presheaf.map (homOfLE (u.image_mono hW'W)).op
        ((u.appIso W).inv (T.presheaf.map (homOfLE le_top).op (ψ.appTop t)))) =
        T.presheaf.map (homOfLE hW'W).op
          (T.presheaf.map (homOfLE le_top).op (ψ.appTop t)) := by
      have hn := ConcreteCategory.congr_hom (u.appIso_inv_naturality (homOfLE hW'W).op)
        (T.presheaf.map (homOfLE le_top).op (ψ.appTop t))
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
      rw [show Y.presheaf.map (homOfLE (u.image_mono hW'W)).op
          ((u.appIso W).inv (T.presheaf.map (homOfLE le_top).op (ψ.appTop t))) =
          (u.appIso W').inv (T.presheaf.map (homOfLE hW'W).op
            (T.presheaf.map (homOfLE le_top).op (ψ.appTop t))) from hn.symm,
        Iso.inv_hom_id_apply]
    rw [hT]
    have hL : (u.appIso W').hom (Y.presheaf.map (homOfLE h₁V).op
        (ι.app V (Scheme.Modules.Hom.app incl V s))) =
        ψ.appLE O' W' hW'ψ (U.ι.app V (Scheme.Modules.Hom.app incl V s)) := by
      rw [Scheme.Hom.appIso_hom', ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE,
        ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appLE, appLE_of_eq hψ,
        Scheme.Hom.comp_appLE, ConcreteCategory.comp_apply]
    rw [hL, hUι, hS1, map_mul]
    congr 1
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp]
    rfl
  · have hR : Set.range (qS ≫ ψ) ⊆ (O' : Set U.toScheme) := by
      rintro _ ⟨x, rfl⟩; exact hpt x
    have hR' : Set.range qS ⊆ ((ψ ⁻¹ᵁ O' : T.Opens) : Set T) := by
      rintro _ ⟨x, rfl⟩; exact hpt x
    have hle : W' ≤ u ⁻¹ᵁ (u ''ᵁ W') := (u.preimage_image_eq W').ge
    have hqu : Set.range qS ⊆ ((u ⁻¹ᵁ (u ''ᵁ W') : T.Opens) : Set T) := fun z hz => hle (hqW' hz)
    rw [pointCoordinates_section']
    erw [ptEval_top_map (qS ≫ ψ) O' hR f]
    rw [ptEval_comp qS ψ O' hR hR', ← ptEval_res qS hW'ψ hR' hqW',
      ptEval_comp qS u (u ''ᵁ W') hq₁ hqu, ← ptEval_res qS hle hqu hqW']
    congr 1
    have key : T.presheaf.map (homOfLE hle).op (u.app (u ''ᵁ W') l₀) = (u.appIso W').hom l₀ := by
      rw [Scheme.Hom.appIso_hom]; rfl
    rw [key, Iso.inv_hom_id_apply]

theorem ptEval_congr {Y : Scheme.{0}} {p p' : Spec (CommRingCat.of ℂ) ⟶ Y} (hpp : p = p')
    (W : Y.Opens) (h : Set.range p ⊆ (W : Set Y)) (h' : Set.range p' ⊆ (W : Set Y))
    (f : Γ(Y, W)) : ptEval p W h f = ptEval p' W h' f := by
  subst hpp; rfl

theorem ptEval_lift {Y : Scheme.{0}} (W : Y.Opens) (g : Spec (CommRingCat.of ℂ) ⟶ W.toScheme)
    (h : Set.range (g ≫ W.ι) ⊆ (W : Set Y)) (v : Γ(Y, W)) :
    ptEval (g ≫ W.ι) W h v = (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      (g.app ⊤ (Y.presheaf.map (homOfLE (W.ι_image_le ⊤)).op v)) := by
  unfold ptEval
  rw [Scheme.Hom.comp_appLE, Scheme.Opens.ι_app,
    ← Scheme.Hom.map_appLE g (show (⊤ : (Spec (CommRingCat.of ℂ)).Opens) ≤ g ⁻¹ᵁ ⊤ from le_top)
      (homOfLE (show (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ W from fun x _ => x.2)).op]
  congr 1
  rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  have hid : (Spec (CommRingCat.of ℂ)).presheaf.map
      (homOfLE (show (⊤ : (Spec (CommRingCat.of ℂ)).Opens) ≤ g ⁻¹ᵁ ⊤ from le_top)).op = 𝟙 _ := by
    rw [show (homOfLE (show (⊤ : (Spec (CommRingCat.of ℂ)).Opens) ≤ g ⁻¹ᵁ ⊤ from le_top)).op =
      𝟙 (op (⊤ : (Spec (CommRingCat.of ℂ)).Opens)) from rfl]
    exact (Spec (CommRingCat.of ℂ)).presheaf.map_id _
  rw [hid]
  erw [ConcreteCategory.id_apply]
  congr 1
  change (Y.presheaf.map _ ≫ Y.presheaf.map _) v = _
  rw [← Functor.map_comp]
  rfl

theorem cartierEval_eq {Y : Scheme.{0}} (U : Y.affineOpens) (p : Spec (CommRingCat.of ℂ) ⟶ Y)
    (hp : Set.range p ⊆ (U.1 : Set Y)) (u : Γ(Y, U.1)) :
    cartierPointEquationEvaluation U p hp u = ptEval p U.1 hp u := by
  rw [ptEval_congr (cartierPointLift_fac U p hp).symm U.1 hp
    (by rw [cartierPointLift_fac]; exact hp), ptEval_lift]
  unfold cartierPointEquationEvaluation
  rw [Scheme.Opens.ι_appIso, Iso.refl_hom]
  rfl

theorem sectionEval_eq {Y : Scheme.{0}} (π : Y ⟶ Spec (CommRingCat.of ℂ)) (W : Y.Opens)
    (q : AffineSchemePoint π W) (h : Set.range (q.1 ≫ W.ι) ⊆ (W : Set Y)) (s : Γ(Y, W)) :
    AffineSchemePoint.sectionEvaluation π q s = ptEval (q.1 ≫ W.ι) W h s := by
  rw [ptEval_lift]
  have hΓ : (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom :=
    (Iso.inv_eq_inv (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ))
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm).2 rfl
  rw [hΓ]
  rfl

/-- Reading a `tA`-coordinate in the `t'`-frame, with `tA = v · t'`. -/
theorem cartier_ratio {Y : Scheme.{0}} (J : Y.IdealSheafData) (UG WI : Y.affineOpens)
    (hWU : WI.1 ≤ UG.1) (t' : Γ(Y, UG.1)) (ht' : t' ∈ nonZeroDivisors Γ(Y, UG.1))
    (hG : J.ideal UG = Ideal.span {t'}) (p : Spec (CommRingCat.of ℂ) ⟶ Y)
    (hpG : Set.range p ⊆ (UG.1 : Set Y)) (hpW : Set.range p ⊆ (WI.1 : Set Y))
    (tA : Γ(Y, WI.1)) (htA : tA ∈ nonZeroDivisors Γ(Y, WI.1))
    (hA : J.ideal WI = Ideal.span {tA}) (v : Γ(Y, WI.1))
    (hv : tA = v * Y.presheaf.map (homOfLE hWU).op t') (z : ℂ) :
    cartierGeometricPointCoordinates J UG t' ht' hG p hpG
        ((cartierGeometricPointCoordinates J WI tA htA hA p hpW).symm z) =
      z * ptEval p WI.1 hpW v := by
  have hW := (cfrLocal% actualRRHorizontalAffine_restrictSpan_receiver) J WI UG hWU t' hG
  have htW := VasiuICM.affineRestriction_mem_nonZeroDivisors UG WI hWU ht'
  rw [(cfrUnit% actualRRHorizontalAffine_coordinateRestriction_receiver) J UG WI hWU t' ht' hG p
      hpG hpW hW htW,
    cartierGeometricPointCoordinates_change J WI (Y.presheaf.map (homOfLE hWU).op t') tA
      htW htA hW hA p hpW v hv,
    LinearEquiv.apply_symm_apply, cartierEval_eq, mul_comm]

/-- `frame_ratio` with the point named. -/
theorem frame_ratio' {X Y T : Scheme.{0}} (ι : Y ⟶ X) (I : X.Modules)
    (incl : I ⟶ SheafOfModules.unit X.ringCatSheaf) (U : X.Opens)
    (e : I.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (t : Γ(U.toScheme, ⊤))
    (ht : Scheme.Modules.Hom.app (e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map incl ≫
      (Scheme.Modules.restrictUnitIso U.ι).hom) ⊤ (1 : Γ(U.toScheme, ⊤)) = t)
    (u : T ⟶ Y) [IsOpenImmersion u] (ψ : T ⟶ U.toScheme) (hψ : u ≫ ι = ψ ≫ U.ι)
    (W : T.Opens) (qS : Spec (CommRingCat.of ℂ) ⟶ T) (hqS : Set.range qS ⊆ (W : Set T))
    (q : Spec (CommRingCat.of ℂ) ⟶ Y) (hq : qS ≫ u = q)
    (V : X.Opens) (hV : Set.range (q ≫ ι) ⊆ (V : Set X)) (s : Γ(I, V))
    (O : Y.Opens) (hO : Set.range q ⊆ (O : Set Y))
    (hp : (qS ≫ ψ) ≫ U.ι = q ≫ ι) :
    ∃ (W₁ : Y.Opens) (h₁ : W₁ ≤ u ''ᵁ W) (h₁V : W₁ ≤ ι ⁻¹ᵁ V) (_ : W₁ ≤ O)
      (hq₁ : Set.range q ⊆ (W₁ : Set Y)) (l₀ : Γ(Y, W₁)),
      Y.presheaf.map (homOfLE h₁V).op (ι.app V (Scheme.Modules.Hom.app incl V s)) =
        l₀ * Y.presheaf.map (homOfLE h₁).op
          ((u.appIso W).inv (T.presheaf.map (homOfLE le_top).op (ψ.appTop t))) ∧
      geometricComplexPointFibreCoordinates I (q ≫ ι) U (qS ≫ ψ) hp e
          (geometricComplexPointSection I (q ≫ ι) V hV s) = ptEval q W₁ hq₁ l₀ := by
  subst hq
  exact frame_ratio ι I incl U e t ht u ψ hψ W qS hqS V hV s O hO hp

/-- **Coordinate chain (generic).** The selected-support coordinate of the point
value of `s`, read in the `t'` frame, is the point value of `l₀ · v`. -/
theorem coord_chain {X Y : Scheme.{0}} (ι : Y ⟶ X) (I : X.Modules) (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    (U : X.Opens) (qU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hqU : qU ≫ U.ι = q ≫ ι)
    (e : I.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (UG WI : Y.affineOpens) (hWU : WI.1 ≤ UG.1) (t' : Γ(Y, UG.1))
    (ht' : t' ∈ nonZeroDivisors Γ(Y, UG.1)) (hG : q.ker.ideal UG = Ideal.span {t'})
    (hpG : Set.range q ⊆ (UG.1 : Set Y)) (hpW : Set.range q ⊆ (WI.1 : Set Y))
    (tA : Γ(Y, WI.1)) (htA : tA ∈ nonZeroDivisors Γ(Y, WI.1))
    (hA : q.ker.ideal WI = Ideal.span {tA}) (v : Γ(Y, WI.1))
    (hv : tA = v * Y.presheaf.map (homOfLE hWU).op t')
    (V : X.Opens) (s : Γ(I, V)) (hx : Set.range q ⊆ ((ι ⁻¹ᵁ V : Y.Opens) : Set Y))
    (hV : Set.range (q ≫ ι) ⊆ (V : Set X))
    (W₁ : Y.Opens) (h₁ : W₁ ≤ WI.1) (hq₁ : Set.range q ⊆ (W₁ : Set Y)) (l₀ : Γ(Y, W₁))
    (hb : geometricComplexPointFibreCoordinates I (q ≫ ι) U qU hqU e
      (geometricComplexPointSection I (q ≫ ι) V hV s) = ptEval q W₁ hq₁ l₀) :
    cartierGeometricPointCoordinates q.ker UG t' ht' hG q hpG
      ((cartierGeometricPointCoordinates q.ker WI tA htA hA q hpW).symm
        ((((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
          ((Scheme.Modules.pullbackComp q ι).app I)).toLinearEquiv.trans
          (geometricComplexPointFibreCoordinates I (q ≫ ι) U qU hqU e))
          (geometricComplexPointSection ((Scheme.Modules.pullback ι).obj I) q (ι ⁻¹ᵁ V) hx
            (((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app I).app V s)))) =
      ptEval q W₁ hq₁ (l₀ * Y.presheaf.map (homOfLE h₁).op v) := by
  rw [LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    TraceFramePointNorms.pointSection_comp ι I q V hx hV s, hb,
    cartier_ratio q.ker UG WI hWU t' ht' hG q hpG hpW tA htA hA v hv, ptEval_mul, ptEval_res]

end ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCartierFrame

namespace ArithCoh.Faltings.RiemannRochConstruction
open TraceFrameCartierFrame
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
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
  (p : (cfrLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (cfrLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (cfrLines% actualRRPrimeClosure_isIntegral) C₀ p
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ (E)) :=
  primeHorizontalGenericField_field C₀ (E)
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ (E)) :=
  primeHorizontalGenericField_finite C₀ (E)
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ (E)) :=
  primeHorizontalGenericField_separable C₀ (E)
local notation "I" => (cfrLines% actualRRPrimeNegative) C₀ p
local notation "iP" => (cfrLines% actualRRPrimeImmersion) C₀ p
local notation "ιw" => complexFibreι C₀ w.embedding
local notation "Y" => complexFibre C₀ w.embedding
local notation "q[" j "]" => (cfrOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j

section OriginalChart
variable (U : C.X.Opens) (hU : IsAffineOpen U)
  (e : (immersionIdealSheaf ((cfrLines% actualRRPrimeImmersion)
    (C.toProjectiveFlatRelativeCurve) p)).restrict U.ι ≅
    SheafOfModules.unit U.toScheme.ringCatSheaf)
local instance : IsAffine U.toScheme := hU
local instance : Algebra (𝓞 K) (U.toScheme.presheaf.obj (Opposite.op ⊤)) :=
  (U.ι ≫ C.f).sectionsAlgebra ⊤
local notation "gu" => (cfrChart% actualRRHorizontalAffine_originalTensorChart)
  C₀ U hU w.embedding
local instance : IsOpenImmersion (gu) :=
  (cfrChart% actualRRHorizontalAffine_originalTensorChart_open) C₀ U hU w.embedding
local notation "gd[" j "]" => (cfrPoint% actualRRHorizontalPointOriginalGreenData)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)

set_option maxHeartbeats 2000000 in
/-- **(D) at an abstract original chart.** -/
theorem actualRRCartierFactor_frameRatio_atChart :
    letI : Algebra (𝓞 K) ℂ := (w.embedding.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : Algebra K ℂ := w.embedding.toAlgebra
    ∀ (j : Fin (primeHorizontalOrderedPoints C₀ (E) w.embedding).length)
      (W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] (U.toScheme.presheaf.obj (Opposite.op ⊤))))).affineOpens)
      (hAway : ∀ b : primeHorizontalPointIndex K (primeHorizontalGenericField C₀ (E)),
        primeHorizontalOriginalPoint C₀ (E) w.embedding b ≠ q[j] →
          (primeHorizontalOriginalPoint C₀ (E) w.embedding b).val default ∉ ((gu) ''ᵁ W.1))
      (hWG : (gu) ''ᵁ W.1 ≤ (complexFibre C₀ w.embedding).basicOpen (gd[j]).1)
      (hqW : Set.range (q[j]).val ⊆ (((gu) ''ᵁ W.1 : (Y).Opens) : Set (Y)))
      (Vc : C.X.Opens) (sx : Γ(I, Vc))
      (hV : Set.range ((q[j]).val ≫ ιw) ⊆ (Vc : Set C.X))
      (hx : Set.range (q[j]).val ⊆ ((ιw ⁻¹ᵁ Vc : (Y).Opens) : Set (Y)))
      (O : (Y).Opens) (hO : Set.range (q[j]).val ⊆ (O : Set (Y))),
    ∃ (W₁ : (Y).Opens) (h₁G : W₁ ≤ (complexFibre C₀ w.embedding).basicOpen (gd[j]).1)
      (h₁V : W₁ ≤ ιw ⁻¹ᵁ Vc) (_ : W₁ ≤ O) (hq₁ : Set.range (q[j]).val ⊆ (W₁ : Set (Y)))
      (l : Γ(Y, W₁)),
      (Y).presheaf.map (homOfLE h₁V).op ((ιw).app Vc
          (Scheme.Modules.Hom.app (immersionIdealInclusion iP) Vc sx)) =
        l * (Y).presheaf.map (homOfLE h₁G).op (gd[j]).2.2.1 ∧
      (cfrPoint% actualRRHorizontalPointOriginalGreenCoordinates)
          (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
          (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
          (hConnected := hConnected)
        ((cfrResidue% actualRRCanonicalSelectedArithmeticIdealPointEquivAtChart)
          C hregular hdim hSmooth w P A hConnected p hp U hU e j W hAway hWG hqW
          (geometricComplexPointSection ((Scheme.Modules.pullback ιw).obj I) (q[j]).val
            (ιw ⁻¹ᵁ Vc) hx
            (((Scheme.Modules.pullbackPushforwardAdjunction ιw).unit.app I).app Vc sx))) =
        ptEval (q[j]).val W₁ hq₁ l := by
  intro j W hAway hWG hqW Vc sx hV hx O hO
  letI : IsAffine U.toScheme := hU
  letI : Algebra (𝓞 K) ℂ := (w.embedding.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : Algebra K ℂ := w.embedding.toAlgebra
  have hg := (cfrUnit% actualRRHorizontalAffine_frozenGreen_norm_arithmeticEquation)
    (C := C₀) (p := p) (U := U) (e := e) (hdim := hdim) (hp := hp) (hU := hU)
    (σ := w.embedding) (hregular := hregular) (hSmooth := hSmooth) (P := P) (A := A)
    (hConnected := hConnected) j W hAway hWG hqW
  let ψ : Spec (CommRingCat.of (ℂ ⊗[𝓞 K] (U.toScheme.presheaf.obj (Opposite.op ⊤)))) ⟶
      U.toScheme :=
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
      U.toScheme.presheaf.obj (Opposite.op ⊤) →+* ℂ ⊗[𝓞 K] (U.toScheme.presheaf.obj (Opposite.op ⊤)))) ≫
      U.toScheme.isoSpec.inv
  have hψ : gu ≫ ιw = ψ ≫ U.ι := by
    rw [(cfrChart% actualRRHorizontalAffine_originalTensorChart_first) C₀ U hU w.embedding]
    simp only [ψ, Category.assoc]
  let qS := IsOpenImmersion.lift (gu) (q[j]).val (hqW.trans (Set.image_subset_range _ _))
  have hqS : qS ≫ gu = (q[j]).val := IsOpenImmersion.lift_fac _ _ _
  have hqSW : Set.range qS ⊆ (W.1 : Set _) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hqW ⟨x, rfl⟩
    have hzz : (gu) z = (gu) (qS x) := hzx.trans (by rw [← hqS]; rfl)
    rw [← (gu).isOpenEmbedding.injective hzz]
    exact hz
  have ht := (originalPointFunctionalLocalCoefficient_restrict I (immersionIdealInclusion iP) U e).symm.trans
    ((cfrSection% actualRRPrimeNativeFrame_coefficient) (C := C₀) (q := p) (U := U) (e := e))
  have hp' : (qS ≫ ψ) ≫ U.ι = (q[j]).val ≫ ιw := by
    rw [Category.assoc, ← hψ, ← Category.assoc, hqS]
  obtain ⟨W₁, h₁, h₁V, h₁O, hq₁, l₀, ha, hb⟩ := frame_ratio' ιw I (immersionIdealInclusion iP) U e
    _ ht (gu) ψ hψ W.1 qS hqSW (q[j]).val hqS Vc hV sx O hO hp'
  let v := Classical.choose hg
  have hspec := Classical.choose_spec (Classical.choose_spec hg)
  have hT : U.toScheme.isoSpec.inv.appTop =
      (Scheme.ΓSpecIso (U.toScheme.presheaf.obj (Opposite.op ⊤))).inv := by
    have h1 : U.toScheme.isoSpec.inv.appTop ≫ U.toScheme.toSpecΓ.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, Scheme.toSpecΓ_isoSpec_inv]
      rfl
    rw [Scheme.toSpecΓ_appTop] at h1
    exact (Iso.comp_hom_eq_id _).mp h1
  have hψt : ψ.appTop ((cfrGen% actualRRHorizontalAffine_originalNativeBasis) C₀ p U e ()).val =
      (Scheme.ΓSpecIso (CommRingCat.of (ℂ ⊗[𝓞 K] (U.toScheme.presheaf.obj (Opposite.op ⊤))))).inv
        ((Algebra.TensorProduct.includeRight.toRingHom :
          U.toScheme.presheaf.obj (Opposite.op ⊤) →+* ℂ ⊗[𝓞 K] (U.toScheme.presheaf.obj (Opposite.op ⊤)))
          ((cfrGen% actualRRHorizontalAffine_originalNativeBasis) C₀ p U e ()).val) := by
    change ((U.toScheme.isoSpec.inv.appTop ≫ (Spec.map _).appTop) _) = _
    rw [hT, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  have htA : ((gu).appIso W.1).inv
      ((Spec (CommRingCat.of (ℂ ⊗[𝓞 K] (U.toScheme.presheaf.obj (Opposite.op ⊤))))).presheaf.map
        (homOfLE le_top).op
        (ψ.appTop ((cfrGen% actualRRHorizontalAffine_originalNativeBasis) C₀ p U e ()).val)) =
      (v : Γ(Y, (gu) ''ᵁ W.1)) * (Y).presheaf.map (homOfLE hWG).op (gd[j]).2.2.1 := by
    refine (congrArg (fun z => ((gu).appIso W.1).inv
      ((Spec (CommRingCat.of (ℂ ⊗[𝓞 K] (U.toScheme.presheaf.obj (Opposite.op ⊤))))).presheaf.map
        (homOfLE le_top).op z)) hψt).trans ?_
    exact hspec.1
  refine ⟨W₁, h₁.trans hWG, h₁V, h₁O, hq₁,
    l₀ * (Y).presheaf.map (homOfLE h₁).op (v : Γ(Y, (gu) ''ᵁ W.1)), ?_, ?_⟩
  · refine ha.trans ((congrArg (fun z => l₀ * (Y).presheaf.map (homOfLE h₁).op z) htA).trans ?_)
    dsimp only
    rw [map_mul, mul_assoc]
    congr 1
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  · have hcoord : (cfrResidue% actualRRCanonicalSelectedArithmeticIdealPointEquivAtChart)
          C hregular hdim hSmooth w P A hConnected p hp U hU e j W hAway hWG hqW
          (geometricComplexPointSection ((Scheme.Modules.pullback ιw).obj I) (q[j]).val
            (ιw ⁻¹ᵁ Vc) hx
            (((Scheme.Modules.pullbackPushforwardAdjunction ιw).unit.app I).app Vc sx)) =
        (cartierGeometricPointCoordinates (q[j]).val.ker
          ⟨(gu) ''ᵁ W.1, W.2.image_of_isOpenImmersion (gu)⟩ _
          (Classical.choose (Classical.choose_spec hg))
          ((cfrFibre% actualRRHorizontalAffine_originalOrderedPoint_span)
            (C := C₀) (p := p) (U := U) (e := e) (hdim := hdim) (hp := hp) (hU := hU)
            (σ := w.embedding) (hregular := hregular) j W hAway) (q[j]).val hqW).symm
          (geometricComplexPointFibreCoordinates I ((q[j]).val ≫ ιw) U (qS ≫ ψ) hp' e
            (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
              ((Scheme.Modules.pullbackComp (q[j]).val ιw).app I)).hom
              (geometricComplexPointSection ((Scheme.Modules.pullback ιw).obj I) (q[j]).val
                (ιw ⁻¹ᵁ Vc) hx
                (((Scheme.Modules.pullbackPushforwardAdjunction ιw).unit.app I).app Vc sx)))) := rfl
    have hGC : (cfrPoint% actualRRHorizontalPointOriginalGreenCoordinates)
          (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
          (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
          (hConnected := hConnected) =
        cartierGeometricPointCoordinates (q[j]).val.ker
          ⟨(complexFibre C₀ w.embedding).basicOpen (gd[j]).1,
            (complexFibreChosenChart C₀ w.embedding hSmooth (q[j])).isAffineOpen.basicOpen (gd[j]).1⟩
          (gd[j]).2.2.1 (gd[j]).2.2.2.1 (gd[j]).2.2.2.2.1 (q[j]).val (gd[j]).2.2.2.2.2.1 := rfl
    have hpc := TraceFramePointNorms.pointSection_comp ιw I (q[j]).val Vc hx hV sx
    rw [hGC]
    refine (congrArg (cartierGeometricPointCoordinates (q[j]).val.ker
          ⟨(complexFibre C₀ w.embedding).basicOpen (gd[j]).1,
            (complexFibreChosenChart C₀ w.embedding hSmooth (q[j])).isAffineOpen.basicOpen (gd[j]).1⟩
          (gd[j]).2.2.1 (gd[j]).2.2.2.1 (gd[j]).2.2.2.2.1 (q[j]).val (gd[j]).2.2.2.2.2.1)
      hcoord).trans ?_
    have hz := (congrArg (geometricComplexPointFibreCoordinates I ((q[j]).val ≫ ιw) U (qS ≫ ψ) hp' e)
      hpc).trans hb
    refine (congrArg (fun z => cartierGeometricPointCoordinates (q[j]).val.ker
          ⟨(complexFibre C₀ w.embedding).basicOpen (gd[j]).1,
            (complexFibreChosenChart C₀ w.embedding hSmooth (q[j])).isAffineOpen.basicOpen (gd[j]).1⟩
          (gd[j]).2.2.1 (gd[j]).2.2.2.1 (gd[j]).2.2.2.2.1 (q[j]).val (gd[j]).2.2.2.2.2.1
        ((cartierGeometricPointCoordinates (q[j]).val.ker
          ⟨(gu) ''ᵁ W.1, W.2.image_of_isOpenImmersion (gu)⟩ _
          (Classical.choose (Classical.choose_spec hg))
          ((cfrFibre% actualRRHorizontalAffine_originalOrderedPoint_span)
            (C := C₀) (p := p) (U := U) (e := e) (hdim := hdim) (hp := hp) (hU := hU)
            (σ := w.embedding) (hregular := hregular) j W hAway) (q[j]).val hqW).symm z)) hz).trans ?_
    refine (cartier_ratio (q[j]).val.ker
      ⟨(complexFibre C₀ w.embedding).basicOpen (gd[j]).1,
        (complexFibreChosenChart C₀ w.embedding hSmooth (q[j])).isAffineOpen.basicOpen (gd[j]).1⟩
      ⟨(gu) ''ᵁ W.1, W.2.image_of_isOpenImmersion (gu)⟩ hWG
      (gd[j]).2.2.1 (gd[j]).2.2.2.1 (gd[j]).2.2.2.2.1 (q[j]).val (gd[j]).2.2.2.2.2.1 hqW _
      (Classical.choose (Classical.choose_spec hg)) _ (v : Γ(Y, (gu) ''ᵁ W.1)) hspec.1 _).trans ?_
    rw [ptEval_mul, ptEval_res]

end OriginalChart
end ArithCoh.Faltings.RiemannRochConstruction
