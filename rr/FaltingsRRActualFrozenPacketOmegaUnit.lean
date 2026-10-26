import FaltingsRROriginalNormalizedAdjunctionScalarLift
import FaltingsRROriginalLineFramePointUnit
import RequestProject.Archimedean.ComplexFibreOmegaAdjunctionAssembly
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackUnit
import RequestProject.SerreLambda.ExtPullbackUnitIsoCoherence

/-! SOURCE ONLY / UNCOMPILED. The actual eta-packet unit, in the original
normal-then-ambient tensor order. No point-chart equality is used. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Archimedean ArithCoh.Geom
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame
open ArithCoh.Archimedean.ComplexFibreAmbientCanonicalFactor
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame
open ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
open ArithCoh.Archimedean.ComplexFibreOmegaAdjunctionAssembly
open scoped TensorProduct
local macro "packetUnit%" n:ident : term =>
  return Lean.mkIdent (`ArithCoh.Archimedean.H1BaseChange ++ n.getId.eraseMacroScopes)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension+1)) {S T : CommRingCat}
  (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ S) (g : S ⟶ T)
  [IsOpenImmersion (Spec.map (f ≫ g))]
  (k : C.regularImmersion.ι) (b : Spec T ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g) ≫
    complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι)
local notation "u" => refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g)
local notation "N" => (complexLine C.toProjectiveFlatRelativeCurve σ
  (arithmeticNormalDeterminant C)).restrict u
local notation "O" => (complexLine C.toProjectiveFlatRelativeCurve σ
  (arithmeticAmbientCanonical C)).restrict u
local notation "n" => (refinedNormalFrame C σ T u k b h).inv.app ⊤ (1:Γ(Spec T,⊤))
local notation "o" => (refinedOriginalAmbientFrame C σ i (f ≫ g)).inv.app ⊤
  (1:Γ(Spec T,⊤))

private theorem normalFactor_unit :
    (normalFactorIso C σ i (f ≫ g) k b h).hom.app ⊤ n =
      tilde.toOpen _ ⊤
        ((dualDeterminantFrame (conormalBasis C σ i (f ≫ g) k b h)).symm 1) := by
  let q := (dualDeterminantFrame
    (conormalBasis C σ i (f ≫ g) k b h)).symm.toModuleIso.hom
  have hq := congrArg (fun z => z (1:T)) (tilde.toOpen_map_app q ⊤)
  change ((tilde.functor T).map q).app ⊤ ((Scheme.ΓSpecIso T).inv (1:T)) =
    tilde.toOpen _ ⊤ (q (1:T)) at hq
  rw [map_one] at hq
  have he := congrArg (fun z => z.app ⊤ (1:Γ(Spec T,⊤)))
    (show (refinedNormalFrame C σ T u k b h).inv ≫
      (normalFactorIso C σ i (f ≫ g) k b h).hom =
        (tildeSelf (R:=T)).inv ≫ (tilde.functor T).map q by
      simp only [normalFactorIso,Iso.trans_hom,Functor.mapIso_hom,
        Category.assoc,Iso.inv_hom_id_assoc]
      rfl)
  simp only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] at he
  exact he.trans hq

private theorem nestedNormalFactor_unit :
    (nestedNormalFactorIso C σ i f g k b h).hom.app ⊤ n =
      tilde.toOpen _ ⊤ (originalRRNormalGenerator C σ i f g k b h) := by
  change ((tilde.functor T).map
    (normalDeterminantAssociativity C σ i f g).toModuleIso.hom).app ⊤
      ((normalFactorIso C σ i (f ≫ g) k b h).hom.app ⊤ n) = _
  rw [normalFactor_unit]
  exact congrArg (fun z => z
    ((dualDeterminantFrame (conormalBasis C σ i (f ≫ g) k b h)).symm 1))
    (tilde.toOpen_map_app
      (normalDeterminantAssociativity C σ i f g).toModuleIso.hom ⊤)

private theorem nestedAmbientFactor_unit :
    (nestedAmbientFactorIso C σ i f g).hom.app ⊤ o =
      tilde.toOpen _ ⊤ ((-1:T)^i.val •
        exteriorPower.ιMulti T C.dimension (nestedAmbientBasis C σ i f g)) := by
  change ((tilde.functor T).map
    (ambientDeterminantAssociativity C σ i f g).toModuleIso.hom).app ⊤
      ((ambientFactorIso C σ i (f ≫ g)).hom.app ⊤ o) = _
  rw [ambientFactorIso_generator_top]
  have ht := congrArg (fun z => z
    ((-1:T)^i.val • exteriorPower.ιMulti T C.dimension
      (extendedAmbientBasis C.toProjectiveFlatRelativeCurve σ i (f ≫ g))))
    (tilde.toOpen_map_app
      (ambientDeterminantAssociativity C σ i f g).toModuleIso.hom ⊤)
  refine ht.trans (congrArg (tilde.toOpen _ ⊤) ?_)
  rw [← signedAmbientDeterminantFrame_symm_one]
  exact nestedAmbient_signed_generator C σ i f g

/-- The actual source section, using the two already fixed original frames. -/
def actualRRFrozenPacketOmegaUnitSection :
    Γ((complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)).restrict u,⊤) :=
  (refinedOmegaTensorIso C σ i f g).inv.app ⊤
    (sheafTensorSection N O ⊤ (n ⊗ₜ[Γ(Spec T,⊤)] o))

/-- The original tensor sheaf map sends this literal packet unit to the
original dual-normal generator tensored with the signed projective wedge. -/
theorem actualRRFrozenPacketOmegaUnitSection_nested :
    (omegaAdjNestedIso C σ i f g k b h).hom.app ⊤
      (actualRRFrozenPacketOmegaUnitSection C σ i f g k b h) =
    tilde.toOpen (nestedAdjunctionModule C σ i f g) ⊤
      (originalRRNormalGenerator C σ i f g k b h ⊗ₜ[T]
        ((-1:T)^i.val • exteriorPower.ιMulti T C.dimension
          (nestedAmbientBasis C σ i f g))) := by
  have he := congrArg (fun z => z.app ⊤
    (sheafTensorSection N O ⊤ (n ⊗ₜ[Γ(Spec T,⊤)] o)))
    (omegaAdjNestedIso_factor_square C σ i f g k b h)
  simp only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] at he
  change _ = _ at he
  dsimp only [actualRRFrozenPacketOmegaUnitSection]
  rw [he]
  change (nestedFactorTensorIso C σ i f g k b h).hom.app ⊤
    ((sheafTensorMap (nestedNormalFactorIso C σ i f g k b h).hom
      (nestedAmbientFactorIso C σ i f g).hom).app ⊤
        (sheafTensorSection N O ⊤ (n ⊗ₜ[Γ(Spec T,⊤)] o))) = _
  rw [sheafTensorSection_map,nestedNormalFactor_unit,nestedAmbientFactor_unit]
  exact nestedFactorTensorIso_section C σ i f g k b h ⊤ _ _

local notation "π" => complexFibreι C.toProjectiveFlatRelativeCurve σ
local notation "V" => OriginalAdjunctionTensorCover.originalTensorCover C (k,i)
local notation "AN" => OriginalAdjunctionTensorCover.normalCoordinates C (k,i)
local notation "AO" => OriginalAdjunctionTensorCover.ambientCoordinates C (k,i)
local notation "sN" => ((AN).e V le_rfl).symm 1
local notation "sO" => ((AO).e V le_rfl).symm 1

include b h in
/-- Both actual factorization triangles put the entire packet in the
original common frame open (k,i). -/
theorem actualRRFrozenPacketOmegaUnit_mem : ⊤ ≤ (u ≫ π) ⁻¹ᵁ V := by
  intro y _
  constructor
  · simpa only [h,Scheme.Hom.comp_apply,Scheme.Opens.ι_apply] using (b y).property
  · have hy := (refinedOriginalAmbientChartMap C σ i (f ≫ g) y).property
    change C.embedding ((u ≫ π) y) ∈ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i
    rw [← Scheme.Hom.comp_apply (u ≫ π) C.embedding y, Category.assoc,
      ← refinedOriginalAmbientChartMap_ι, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
    exact hy
local notation "hu" => actualRRFrozenPacketOmegaUnit_mem C σ i f g k b h

private theorem packetNormal_unit :
    (refinedLinePullbackIso C σ i f g (arithmeticNormalDeterminant C)).inv.app ⊤
      ((packetUnit% unitTop) (u ≫ π) (arithmeticNormalDeterminant C) V hu sN) = n := by
  apply (ConcreteCategory.bijective_of_isIso
    ((refinedNormalFrame C σ T u k b h).hom.app ⊤)).1
  have he : (refinedLinePullbackIso C σ i f g
      (arithmeticNormalDeterminant C)).inv ≫ (refinedNormalFrame C σ T u k b h).hom =
    ((Scheme.Modules.pullbackCongr h).hom.app (arithmeticNormalDeterminant C)) ≫
      pullbackRestrictedProjection (conormalCover C k) b (arithmeticNormalDeterminant C)
        (chartRestrictIso
          (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) k).hom := by
    simp only [refinedLinePullbackIso,refinedNormalFrame,refinedOriginalRestrictionIso,
      pullbackRestrictedProjection,Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,Iso.app_hom,
      Iso.app_inv,Iso.symm_inv,
      Functor.mapIso_hom,CategoryTheory.Functor.map_comp,Category.assoc,Iso.hom_inv_id_assoc,
      Iso.inv_hom_id_assoc,Iso.hom_inv_id_app_assoc,Iso.inv_hom_id_app_assoc]
  have hx := congrArg (fun z => z.app ⊤
    ((packetUnit% unitTop) (u ≫ π) (arithmeticNormalDeterminant C) V hu sN)) he
  simp only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] at hx
  rw [hx,packetUnit% unitTop_congr]
  erw [originalLineFrame_pullback_sectionTop]
  · change (b ≫ (conormalCover C k).ι).appLE V ⊤ _ ((AN).e V le_rfl sN) = _
    rw [LinearEquiv.apply_symm_apply,map_one]
    exact (congrArg (fun z => z.app ⊤ (1:Γ(Spec T,⊤)))
      (refinedNormalFrame C σ T u k b h).inv_hom_id).symm
  all_goals first
    | exact inf_le_left
    | (rw [← h]; exact hu)

include b h in
private def packetAmbientLift :
    Spec T ⟶ (C.embedding ⁻¹ᵁ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i).toScheme :=
  IsOpenImmersion.lift _ (u ≫ π) (by
    rintro y ⟨x,rfl⟩
    rw [Scheme.Opens.range_ι]
    exact (hu (show x ∈ (⊤ : (Spec T).Opens) from trivial)).2)
private theorem packetAmbientLift_fac :
    packetAmbientLift C σ i f g k b h ≫
      (C.embedding ⁻¹ᵁ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i).ι = u ≫ π :=
  IsOpenImmersion.lift_fac _ _ _

private theorem packetAmbient_compAssocApp {S₁ S₂ S₃ S₄ : Scheme.{0}} (f₁ : S₁ ⟶ S₂) (g₁ : S₂ ⟶ S₃)
    (h₁ : S₃ ⟶ S₄) (M : S₄.Modules) :
    (Scheme.Modules.pullbackComp f₁ g₁).inv.app ((Scheme.Modules.pullback h₁).obj M) ≫
      (Scheme.Modules.pullback f₁).map ((Scheme.Modules.pullbackComp g₁ h₁).hom.app M) ≫
      (Scheme.Modules.pullbackComp f₁ (g₁ ≫ h₁)).hom.app M =
    (Scheme.Modules.pullbackComp (f₁ ≫ g₁) h₁).hom.app M ≫
      eqToHom (by rw [Category.assoc]) := by
  have hp := congrArg (fun φ => φ.app M)
    (Scheme.Modules.pseudofunctor_associativity f₁ g₁ h₁)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, eqToHom_app] at hp
  rw [← cancel_epi ((Scheme.Modules.pullbackComp f₁ (g₁ ≫ h₁)).inv.app M ≫
    (Scheme.Modules.pullback f₁).map ((Scheme.Modules.pullbackComp g₁ h₁).inv.app M) ≫
    (Scheme.Modules.pullbackComp f₁ g₁).hom.app ((Scheme.Modules.pullback h₁).obj M))]
  simp only [Category.assoc]
  rw [reassoc_of% hp]
  simp only [Iso.hom_inv_id_app_assoc, ← CategoryTheory.Functor.map_comp_assoc,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_refl]
  rfl

private theorem packetAmbient_compAssocApp' {S₁ S₂ S₃ S₄ : Scheme.{0}} (f₁ : S₁ ⟶ S₂) (g₁ : S₂ ⟶ S₃)
    (h₁ : S₃ ⟶ S₄) (M : S₄.Modules) :
    (Scheme.Modules.pullbackComp f₁ g₁).inv.app ((Scheme.Modules.pullback h₁).obj M) ≫
      (Scheme.Modules.pullback f₁).map ((Scheme.Modules.pullbackComp g₁ h₁).hom.app M) =
    (Scheme.Modules.pullbackComp (f₁ ≫ g₁) h₁).hom.app M ≫
      eqToHom (by rw [Category.assoc]) ≫
      (Scheme.Modules.pullbackComp f₁ (g₁ ≫ h₁)).inv.app M := by
  rw [← cancel_mono ((Scheme.Modules.pullbackComp f₁ (g₁ ≫ h₁)).hom.app M)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact packetAmbient_compAssocApp f₁ g₁ h₁ M

private theorem packetAmbient_compAssocAppInv {S₁ S₂ S₃ S₄ : Scheme.{0}} (f₁ : S₁ ⟶ S₂) (g₁ : S₂ ⟶ S₃)
    (h₁ : S₃ ⟶ S₄) (M : S₄.Modules) :
    (Scheme.Modules.pullbackComp f₁ (g₁ ≫ h₁)).inv.app M ≫
      (Scheme.Modules.pullback f₁).map ((Scheme.Modules.pullbackComp g₁ h₁).inv.app M) ≫
      (Scheme.Modules.pullbackComp f₁ g₁).hom.app ((Scheme.Modules.pullback h₁).obj M) =
    eqToHom (by rw [Category.assoc]) ≫
      (Scheme.Modules.pullbackComp (f₁ ≫ g₁) h₁).inv.app M := by
  have hp := congrArg (fun φ => φ.app M)
    (Scheme.Modules.pseudofunctor_associativity f₁ g₁ h₁)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, eqToHom_app] at hp
  rw [← cancel_mono ((Scheme.Modules.pullbackComp (f₁ ≫ g₁) h₁).hom.app M)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [hp]

private theorem packetAmbient_compCongrApp {S₁ S₂ S₃ : Scheme.{0}} (f₁ : S₁ ⟶ S₂) {g₁ g₂ : S₂ ⟶ S₃}
    (hg : g₁ = g₂) (M : S₃.Modules) :
    (Scheme.Modules.pullbackComp f₁ g₁).inv.app M ≫
      (Scheme.Modules.pullback f₁).map ((Scheme.Modules.pullbackCongr hg).hom.app M) =
    (Scheme.Modules.pullbackCongr (by rw [hg] : f₁ ≫ g₁ = f₁ ≫ g₂)).hom.app M ≫
      (Scheme.Modules.pullbackComp f₁ g₂).inv.app M := by
  subst hg
  simp [Scheme.Modules.pullbackCongr]

private theorem packetAmbient_congrCompApp {S₁ S₂ S₃ : Scheme.{0}} {f₁ f₂ : S₁ ⟶ S₂} (g₁ : S₂ ⟶ S₃)
    (hf : f₁ = f₂) (M : S₃.Modules) :
    (Scheme.Modules.pullbackCongr hf).hom.app ((Scheme.Modules.pullback g₁).obj M) ≫
      (Scheme.Modules.pullbackComp f₂ g₁).hom.app M =
    (Scheme.Modules.pullbackComp f₁ g₁).hom.app M ≫
      (Scheme.Modules.pullbackCongr (by rw [hf] : f₁ ≫ g₁ = f₂ ≫ g₁)).hom.app M := by
  subst hf
  simp [Scheme.Modules.pullbackCongr]

private theorem packetAmbient_coh
    {X₀ F₀ Y₀ P₀ W₀ Y₁ : Scheme.{0}}
    (a₀ : X₀ ⟶ F₀) [IsOpenImmersion a₀] (p₀ : F₀ ⟶ Y₀) (e₀ : Y₀ ⟶ P₀)
    (w₀ : W₀ ⟶ P₀) [IsOpenImmersion w₀] (r₀ : X₀ ⟶ W₀)
    (l₀ : X₀ ⟶ Y₁) (j₀ : Y₁ ⟶ Y₀) [IsOpenImmersion j₀] (q₀ : Y₁ ⟶ W₀)
    (htri : a₀ ≫ p₀ ≫ e₀ = r₀ ≫ w₀) (hfac : a₀ ≫ p₀ = l₀ ≫ j₀)
    (hmr : j₀ ≫ e₀ = q₀ ≫ w₀) (ha : l₀ ≫ q₀ = r₀)
    (M : P₀.Modules)
    (τ : Scheme.Modules.restrict M w₀ ⟶ SheafOfModules.unit W₀.ringCatSheaf) :
    ((Scheme.Modules.pullbackComp a₀ p₀).inv.app ((Scheme.Modules.pullback e₀).obj M) ≫
      (Scheme.Modules.restrictFunctorIsoPullback a₀).inv.app
        ((Scheme.Modules.pullback p₀).obj ((Scheme.Modules.pullback e₀).obj M))) ≫
    ((Scheme.Modules.restrictFunctorIsoPullback a₀).hom.app
        ((Scheme.Modules.pullback p₀).obj ((Scheme.Modules.pullback e₀).obj M)) ≫
      (Scheme.Modules.pullback a₀).map ((Scheme.Modules.pullbackComp p₀ e₀).hom.app M) ≫
      (Scheme.Modules.pullbackComp a₀ (p₀ ≫ e₀)).hom.app M ≫
      (Scheme.Modules.pullbackCongr htri).hom.app M ≫
      (Scheme.Modules.pullbackComp r₀ w₀).inv.app M ≫
      (Scheme.Modules.pullback r₀).map ((Scheme.Modules.restrictFunctorIsoPullback w₀).inv.app M) ≫
      (Scheme.Modules.pullback r₀).map τ ≫ (pullbackUnitIso r₀).hom) =
    (Scheme.Modules.pullbackCongr hfac).hom.app ((Scheme.Modules.pullback e₀).obj M) ≫
      (Scheme.Modules.pullbackComp l₀ j₀).inv.app ((Scheme.Modules.pullback e₀).obj M) ≫
      (Scheme.Modules.pullback l₀).map
        ((Scheme.Modules.restrictFunctorIsoPullback j₀).inv.app
            ((Scheme.Modules.pullback e₀).obj M) ≫
          ((Scheme.Modules.restrictFunctorIsoPullback j₀).hom.app
              ((Scheme.Modules.pullback e₀).obj M) ≫
            (Scheme.Modules.pullbackComp j₀ e₀).hom.app M ≫
            (Scheme.Modules.pullbackCongr hmr).hom.app M ≫
            (Scheme.Modules.pullbackComp q₀ w₀).inv.app M ≫
            (Scheme.Modules.pullback q₀).map
              ((Scheme.Modules.restrictFunctorIsoPullback w₀).inv.app M)) ≫
          (Scheme.Modules.pullback q₀).map τ ≫ (pullbackUnitIso q₀).hom) ≫
      (pullbackUnitIso l₀).hom := by
  subst ha
  set s₀ := (Scheme.Modules.restrictFunctorIsoPullback w₀).inv.app M ≫ τ with hs₀
  have h1 : (Scheme.Modules.pullback l₀).map ((Scheme.Modules.pullback q₀).map s₀) ≫
      (Scheme.Modules.pullback l₀).map (pullbackUnitIso q₀).hom ≫ (pullbackUnitIso l₀).hom =
      (Scheme.Modules.pullbackComp l₀ q₀).hom.app _ ≫
        (Scheme.Modules.pullback (l₀ ≫ q₀)).map s₀ ≫ (pullbackUnitIso (l₀ ≫ q₀)).hom := by
    rw [← pullbackUnitIso_comp_inv l₀ q₀]
    rw [← (Scheme.Modules.pullbackComp l₀ q₀).hom.naturality_assoc s₀]
    simp
  have key : (Scheme.Modules.pullbackComp a₀ p₀).inv.app ((Scheme.Modules.pullback e₀).obj M) ≫
      (Scheme.Modules.pullback a₀).map ((Scheme.Modules.pullbackComp p₀ e₀).hom.app M) ≫
      (Scheme.Modules.pullbackComp a₀ (p₀ ≫ e₀)).hom.app M ≫
      (Scheme.Modules.pullbackCongr htri).hom.app M ≫
      (Scheme.Modules.pullbackComp (l₀ ≫ q₀) w₀).inv.app M =
      (Scheme.Modules.pullbackCongr hfac).hom.app ((Scheme.Modules.pullback e₀).obj M) ≫
      (Scheme.Modules.pullbackComp l₀ j₀).inv.app ((Scheme.Modules.pullback e₀).obj M) ≫
      (Scheme.Modules.pullback l₀).map ((Scheme.Modules.pullbackComp j₀ e₀).hom.app M) ≫
      (Scheme.Modules.pullback l₀).map ((Scheme.Modules.pullbackCongr hmr).hom.app M) ≫
      (Scheme.Modules.pullback l₀).map ((Scheme.Modules.pullbackComp q₀ w₀).inv.app M) ≫
      (Scheme.Modules.pullbackComp l₀ q₀).hom.app ((Scheme.Modules.pullback w₀).obj M) := by
    rw [reassoc_of% packetAmbient_compAssocApp a₀ p₀ e₀ M, reassoc_of% packetAmbient_compAssocApp' l₀ j₀ e₀ M,
      reassoc_of% packetAmbient_compCongrApp l₀ hmr M, packetAmbient_compAssocAppInv l₀ q₀ w₀ M,
      reassoc_of% packetAmbient_congrCompApp e₀ hfac M]
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc]
  simp only [hs₀, CategoryTheory.Functor.map_comp, Category.assoc] at h1
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, CategoryTheory.Functor.map_comp]
  rw [h1, reassoc_of% key]

private theorem packetAmbient_frame :
    (refinedLinePullbackIso C σ i f g (arithmeticAmbientCanonical C)).inv ≫
      (refinedOriginalAmbientFrame C σ i (f ≫ g)).hom =
    ((Scheme.Modules.pullbackCongr (packetAmbientLift_fac C σ i f g k b h).symm).hom.app
      (arithmeticAmbientCanonical C)) ≫
    pullbackRestrictedProjection
      (C.embedding ⁻¹ᵁ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
      (packetAmbientLift C σ i f g k b h) (arithmeticAmbientCanonical C)
      (pullbackLocalFrame C.embedding (ArithCoh.Projective.omegaPN (𝓞 K) C.dimension)
        (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
        (ArithCoh.Projective.PNTwist_restrict (𝓞 K) C.dimension
          (-((C.dimension:ℤ)+1)) i)).hom := by
  have ha : packetAmbientLift C σ i f g k b h ≫
      (C.embedding ∣_ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i) =
      refinedOriginalAmbientChartMap C σ i (f ≫ g) := by
    apply (cancel_mono (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i).ι).mp
    rw [Category.assoc,morphismRestrict_ι,← Category.assoc,
      packetAmbientLift_fac C σ i f g k b h,refinedOriginalAmbientChartMap_ι]
    simp only [Category.assoc]
  have key := packetAmbient_coh (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g))
    (complexFibreι C.toProjectiveFlatRelativeCurve σ) C.embedding
    (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i).ι
    (refinedOriginalAmbientChartMap C σ i (f ≫ g))
    (packetAmbientLift C σ i f g k b h)
    (C.embedding ⁻¹ᵁ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i).ι
    (C.embedding ∣_ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
    (refinedOriginalAmbientChart_triangle C σ i (f ≫ g))
    (packetAmbientLift_fac C σ i f g k b h).symm
    (morphismRestrict_ι C.embedding (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)).symm
    ha (ArithCoh.Projective.omegaPN (𝓞 K) C.dimension)
    (ArithCoh.Projective.PNTwist_restrict (𝓞 K) C.dimension (-((C.dimension:ℤ)+1)) i).hom
  simp only [refinedLinePullbackIso,refinedOriginalAmbientFrame,
    refinedOriginalAmbientRestrictionIso,pullbackLocalFrame,pullbackRestrictionIso,
    pullbackRestrictedProjection,Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,Iso.app_hom,
    Iso.app_inv,Functor.mapIso_hom,CategoryTheory.Functor.map_comp,Category.assoc]
  simp only [CategoryTheory.Functor.map_comp,Category.assoc] at key
  exact key

private theorem packetAmbient_unit :
    (refinedLinePullbackIso C σ i f g (arithmeticAmbientCanonical C)).inv.app ⊤
      ((packetUnit% unitTop) (u ≫ π) (arithmeticAmbientCanonical C) V hu sO) = o := by
  apply (ConcreteCategory.bijective_of_isIso
    ((refinedOriginalAmbientFrame C σ i (f ≫ g)).hom.app ⊤)).1
  have hx := congrArg (fun z => z.app ⊤
    ((packetUnit% unitTop) (u ≫ π) (arithmeticAmbientCanonical C) V hu sO))
    (packetAmbient_frame C σ i f g k b h)
  simp only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] at hx
  rw [hx,packetUnit% unitTop_congr]
  erw [originalLineFrame_pullback_sectionTop]
  · change (packetAmbientLift C σ i f g k b h ≫ _).appLE V ⊤ _
      ((AO).e V le_rfl sO) = _
    rw [LinearEquiv.apply_symm_apply,map_one]
    exact (congrArg (fun z => z.app ⊤ (1:Γ(Spec T,⊤)))
      (refinedOriginalAmbientFrame C σ i (f ≫ g)).inv_hom_id).symm
  all_goals first
    | exact inf_le_right
    | (rw [packetAmbientLift_fac C σ i f g k b h]; exact hu)

private theorem tensorSection_restrict {X : Scheme.{0}} (F G : X.Modules)
    {«V» W : X.Opens} (e : W ≤ «V») (x : Γ(F,«V»)) (y : Γ(G,«V»)) :
    (sheafTensor F G).presheaf.map (homOfLE e).op
      (sheafTensorSection F G «V» (x ⊗ₜ[Γ(X,«V»)] y)) =
    sheafTensorSection F G W
      (F.presheaf.map (homOfLE e).op x ⊗ₜ[Γ(X,W)]
        G.presheaf.map (homOfLE e).op y) := by
  exact (congrArg (fun z => z (x ⊗ₜ[Γ(X,«V»)] y))
    (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
      (PresheafOfModules.Monoidal.tensorObj (R:=X.presheaf) F.val G.val)).naturality
        (homOfLE e).op)).symm

/-- The packet unit is the literal original arithmetic section pulled through
the SAME refinedLinePullbackIso. This closes both factor normalizations. -/
theorem actualRRFrozenPacketOmegaUnitSection_original :
    actualRRFrozenPacketOmegaUnitSection C σ i f g k b h =
    (refinedLinePullbackIso C σ i f g (omegaAdj C)).inv.app ⊤
      ((packetUnit% unitTop) (u ≫ π) (omegaAdj C) V hu
        (sheafTensorSection (arithmeticNormalDeterminant C)
          (arithmeticAmbientCanonical C) V (sN ⊗ₜ[Γ(C.X,V)] sO))) := by
  apply (ConcreteCategory.bijective_of_isIso
    ((refinedOmegaTensorIso C σ i f g).hom.app ⊤)).1
  have hT := ArithCoh.Archimedean.OriginalTensorPullbackNormalization.originalTensorPullbackIso_unit_tmul
    (u ≫ π) (OriginalAdjunctionTensorCover.originalTensorCover C)
    (OriginalAdjunctionTensorCover.normalCoordinates C)
    (OriginalAdjunctionTensorCover.ambientCoordinates C)
    (OriginalAdjunctionTensorCover.cover C) (k,i) V le_rfl sN sO
  have hTtop := congrArg
    ((sheafTensor ((Scheme.Modules.pullback (u ≫ π)).obj (arithmeticNormalDeterminant C))
      ((Scheme.Modules.pullback (u ≫ π)).obj (arithmeticAmbientCanonical C))).presheaf.map
        (homOfLE hu).op) hT
  rw [← packetUnit% unitTop_map,tensorSection_restrict] at hTtop
  change _ = sheafTensorSection
      ((Scheme.Modules.pullback (u ≫ π)).obj (arithmeticNormalDeterminant C))
      ((Scheme.Modules.pullback (u ≫ π)).obj (arithmeticAmbientCanonical C)) ⊤
      ((packetUnit% unitTop) (u ≫ π) (arithmeticNormalDeterminant C) V hu sN ⊗ₜ[Γ(Spec T,⊤)]
        (packetUnit% unitTop) (u ≫ π) (arithmeticAmbientCanonical C) V hu sO) at hTtop
  have hE := congrArg (fun z => z.app ⊤
    (sheafTensorSection N O ⊤ (n ⊗ₜ[Γ(Spec T,⊤)] o)))
    (refinedOmegaTensorIso C σ i f g).inv_hom_id
  change (refinedOmegaTensorIso C σ i f g).hom.app ⊤
    ((refinedOmegaTensorIso C σ i f g).inv.app ⊤ _) = _
  rw [show (refinedOmegaTensorIso C σ i f g).hom.app ⊤
    ((refinedOmegaTensorIso C σ i f g).inv.app ⊤ _) =
      sheafTensorSection N O ⊤ (n ⊗ₜ[Γ(Spec T,⊤)] o) from hE]
  have hL := congrArg (fun z => z.app ⊤
    ((packetUnit% unitTop) (u ≫ π) (omegaAdj C) V hu
      (sheafTensorSection (arithmeticNormalDeterminant C)
        (arithmeticAmbientCanonical C) V (sN ⊗ₜ[Γ(C.X,V)] sO))))
    (refinedLinePullbackIso C σ i f g (omegaAdj C)).inv_hom_id
  simp only [refinedOmegaTensorIso,Iso.trans_hom,Iso.symm_hom,
    Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply]
  rw [show (refinedLinePullbackIso C σ i f g (omegaAdj C)).hom.app ⊤
      ((refinedLinePullbackIso C σ i f g (omegaAdj C)).inv.app ⊤
        ((packetUnit% unitTop) (u ≫ π) (omegaAdj C) V hu
          (sheafTensorSection (arithmeticNormalDeterminant C)
            (arithmeticAmbientCanonical C) V (sN ⊗ₜ[Γ(C.X,V)] sO)))) =
      (packetUnit% unitTop) (u ≫ π) (omegaAdj C) V hu
          (sheafTensorSection (arithmeticNormalDeterminant C)
            (arithmeticAmbientCanonical C) V (sN ⊗ₜ[Γ(C.X,V)] sO)) from hL]
  erw [hTtop]
  rw [show (sheafTensorIso (refinedLinePullbackIso C σ i f g (arithmeticNormalDeterminant C)).symm
      (refinedLinePullbackIso C σ i f g (arithmeticAmbientCanonical C)).symm).hom =
    sheafTensorMap (refinedLinePullbackIso C σ i f g (arithmeticNormalDeterminant C)).inv
      (refinedLinePullbackIso C σ i f g (arithmeticAmbientCanonical C)).inv from rfl]
  rw [sheafTensorSection_map,packetNormal_unit C σ i f g k b h,
    packetAmbient_unit C σ i f g k b h]

end ArithCoh.Faltings.RiemannRochConstruction
