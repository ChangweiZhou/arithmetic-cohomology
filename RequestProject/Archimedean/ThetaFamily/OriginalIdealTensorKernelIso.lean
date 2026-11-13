import RequestProject.Archimedean.ThetaFamily.OriginalIdealTensorKernelMap
import RequestProject.Archimedean.ThetaFamily.OriginalTensorLocalFrames
import RequestProject.DRR.Divisor.InsertionKernelRestrictionCore
import RequestProject.DRR.Divisor.TwistUnitIdealCore
import RequestProject.RelativeCanonical.SectionFrameRestrictionFormula

/-!
# The same original ideal multiplication is the insertion-kernel isomorphism

The forward map is the checked original kernel lift.
The only inverse calculation is on genuine common ideal/coefficient frame
opens. The original kernel restriction comparison is normalized against its
literal inclusion; the local inverse sends an ideal section to its pure tensor
with the coefficient frame. No tensor/restriction comparison is assumed.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Curves ArithCoh.ProjectiveFiniteness
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily

variable {X D : Scheme.{0}}

private theorem originalKernelSquareIso_hom_ι
    {C : Type*} [Category C] [Abelian C]
    {A B P Q E G H : C}
    (a : A ⟶ B) (b : A ⟶ P) (c : P ⟶ Q) (d : Q ⟶ E) (k : B ⟶ E)
    (p : P ⟶ G) (q : Q ⟶ H) (z : G ⟶ H)
    [IsIso b] [IsIso d] [IsIso k] [IsIso p] [IsIso q]
    (h : a ≫ k = (b ≫ c) ≫ d) (hz : c ≫ q = p ≫ z) :
    (kernelSquareIso a b c d k p q z h hz).hom ≫ kernel.ι z =
      kernel.ι a ≫ b ≫ p := by
  simp only [kernelSquareIso, Iso.trans_hom, Iso.symm_hom,
    kernel.mapIso_hom, kernel.map, asIso_hom, kernelCompMono_hom,
    kernelCompMono_inv, kernelIsIsoComp_hom, Category.assoc,
    kernel.lift_ι, kernel.lift_ι_assoc, kernelIsoOfEq_hom_comp_ι_assoc]

private theorem originalKernelRestrictionIso_hom_ι
    (s : D ⟶ X) (N : X.Modules) (U : X.Opens) :
    (twistDownRestrictionIso s N U).hom ≫
        kernel.ι
          ((Scheme.Modules.pullbackPushforwardAdjunction (s ∣_ U)).unit.app
            ((Scheme.Modules.pullback U.ι).obj N)) =
      (Scheme.Modules.restrictFunctor U.ι).map
          (kernel.ι
            ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app N)) ≫
        ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N).hom := by
  have hunit :
      (Scheme.Modules.restrictFunctor U.ι).map
          ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app N) ≫
        (Scheme.Modules.restrictAdjunction U.ι).counit.app
          ((Scheme.Modules.pullback U.ι).obj N) =
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N).hom := by
    have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
      (Scheme.Modules.restrictAdjunction U.ι)
      (Scheme.Modules.pullbackPushforwardAdjunction U.ι) N
    have h' := congrArg
      ((Scheme.Modules.restrictAdjunction U.ι).homEquiv N
        ((Scheme.Modules.pullback U.ι).obj N)).symm h
    simpa only [Equiv.symm_apply_apply, Adjunction.homEquiv_counit] using h'.symm
  simpa only [twistDownRestrictionIso, Iso.trans_hom, Category.assoc,
    originalKernelSquareIso_hom_ι, PreservesKernel.iso_hom,
    kernelComparison_comp_ι_assoc] using congrArg
      (fun f => (Scheme.Modules.restrictFunctor U.ι).map
        (kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app N)) ≫ f)
      hunit

private theorem originalKernelLocalUnitFrameIso_inclusion
    (s : D ⟶ X) (M : X.Modules) (U : X.Opens)
    (t : M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    (twistDownLocalUnitFrameIso s M U t).hom ≫
        (Scheme.Modules.restrictFunctor U.ι).map
          (kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app
            (SheafOfModules.unit X.ringCatSheaf))) ≫
        (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app
            (SheafOfModules.unit X.ringCatSheaf)) ≪≫
          ArithCoh.RelativeCanonical.pullbackUnitIso U.ι).hom =
      (Scheme.Modules.restrictFunctor U.ι).map
          (kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app M)) ≫
        t.hom := by
  let R := Scheme.Modules.restrictFunctor U.ι
  let P := Scheme.Modules.pullback U.ι
  let η := (Scheme.Modules.pullbackPushforwardAdjunction s).unit
  let ηU := (Scheme.Modules.pullbackPushforwardAdjunction (s ∣_ U)).unit
  let O := SheafOfModules.unit X.ringCatSheaf
  let ρ (N : X.Modules) := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app N
  let r (N : X.Modules) := twistDownRestrictionIso s N U
  let k (N : X.Modules) := R.map (kernel.ι (η.app N))
  let k' (N : X.Modules) := kernel.ι (ηU.app (P.obj N))
  let v := ArithCoh.RelativeCanonical.pullbackUnitIso U.ι
  let c := (ρ M).symm ≪≫ t ≪≫ v.symm
  let q := twistDownIsoOfIso (s ∣_ U) c
  have hres (N : X.Modules) :
      (r N).hom ≫ k' N = k N ≫ (ρ N).hom :=
    originalKernelRestrictionIso_hom_ι s N U
  have hinv : (r O).inv ≫ k O ≫ (ρ O).hom = k' O := by
    have h := congrArg (fun z => (r O).inv ≫ z) (hres O)
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h.symm
  have hq : q.hom ≫ k' O = k' M ≫ c.hom := by
    exact kernel.lift_ι _ _ _
  change
    ((r M).hom ≫ q.hom ≫ (r O).inv) ≫ k O ≫
        ((ρ O).hom ≫ v.hom) = k M ≫ t.hom
  calc
    _ = ((r M).hom ≫ q.hom ≫
          ((r O).inv ≫ k O ≫ (ρ O).hom)) ≫ v.hom := by
        simp only [Category.assoc]
    _ = ((r M).hom ≫ (q.hom ≫ k' O)) ≫ v.hom := by rw [hinv]
    _ = ((r M).hom ≫ (k' M ≫ c.hom)) ≫ v.hom := by rw [hq]
    _ = ((r M).hom ≫ k' M) ≫ c.hom ≫ v.hom := by
        simp only [Category.assoc]
    _ = (k M ≫ (ρ M).hom) ≫ c.hom ≫ v.hom := by rw [hres M]
    _ = k M ≫ t.hom := by simp only [c, Iso.trans_hom, Iso.symm_hom,
        Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

private def originalUnitKernelIdealIso (s : D ⟶ X) [IsClosedImmersion s] :
    twistDown s (SheafOfModules.unit X.ringCatSheaf) ≅ s.ker.toModules :=
  twistDownUnitIso s ≪≫ originalClosedImmersion_idealModulesIso s

private theorem originalUnitKernelIdealIso_inclusion
    (s : D ⟶ X) [IsClosedImmersion s] :
    (originalUnitKernelIdealIso s).hom ≫ s.ker.toModulesι =
      kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app
        (SheafOfModules.unit X.ringCatSheaf)) := by
  rw [originalUnitKernelIdealIso, Iso.trans_hom, Category.assoc,
    originalClosedIdealIso_inclusion]
  simp only [twistDownUnitIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    immersionIdealInclusion, kernelIsoOfEq_hom_comp_ι, kernelCompMono_inv,
    kernel.lift_ι]

private def originalCoefficientRestrictionIso (M : X.Modules) (U : X.Opens)
    (τ : Γ(M, U)) (hτ : Scheme.Modules.IsFrameOn τ U) :
    M.restrict U.ι ≅ (Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.unit X.ringCatSheaf) :=
  sectionFrameRestrictionUnitIso M U τ hτ ≪≫
    (Scheme.Modules.restrictUnitIso U.ι).symm

private theorem originalCoefficientRestrictionIso_inv_app
    (M : X.Modules) (U : X.Opens)
    (τ : Γ(M, U)) (hτ : Scheme.Modules.IsFrameOn τ U)
    (V : U.toScheme.Opens) (a : Γ(X, U.ι ''ᵁ V)) :
    (originalCoefficientRestrictionIso M U τ hτ).inv.app V a =
      a • M.presheaf.map (homOfLE (U.ι_image_le V)).op τ := by
  change (sectionFrameRestrictionUnitIso M U τ hτ).inv.val.app
      (op V) ((U.ι.appIso V).hom a) = _
  rw [sectionFrameRestrictionUnitIso_inv_apply]
  have hcancel : (U.ι.appIso V).inv ((U.ι.appIso V).hom a) = a :=
    ConcreteCategory.congr_hom (U.ι.appIso V).hom_inv_id a
  rw [hcancel]
  rfl

private def originalKernelLocalIdealIso (s : D ⟶ X) [IsClosedImmersion s]
    (M : X.Modules) (U : X.Opens)
    (τ : Γ(M, U)) (hτ : Scheme.Modules.IsFrameOn τ U) :
    (twistDown s M).restrict U.ι ≅ s.ker.toModules.restrict U.ι :=
  twistDownLocalUnitFrameIso s M U
    (originalCoefficientRestrictionIso M U τ hτ ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback U.ι).app
        (SheafOfModules.unit X.ringCatSheaf) ≪≫ pullbackUnitIso U.ι) ≪≫
    (Scheme.Modules.restrictFunctor U.ι).mapIso (originalUnitKernelIdealIso s)

private theorem originalKernelLocalIdealIso_inclusion
    (s : D ⟶ X) [IsClosedImmersion s]
    (M : X.Modules) (U : X.Opens)
    (τ : Γ(M, U)) (hτ : Scheme.Modules.IsFrameOn τ U) :
    (originalKernelLocalIdealIso s M U τ hτ).hom ≫
        (Scheme.Modules.restrictFunctor U.ι).map s.ker.toModulesι =
      (Scheme.Modules.restrictFunctor U.ι).map (insertionSequence s M).f ≫
        (originalCoefficientRestrictionIso M U τ hτ).hom := by
  let v := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app
      (SheafOfModules.unit X.ringCatSheaf) ≪≫ pullbackUnitIso U.ι
  apply (cancel_mono v.hom).1
  dsimp only [originalKernelLocalIdealIso, Iso.trans_hom, Functor.mapIso_hom]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, originalUnitKernelIdealIso_inclusion]
  simpa only [Iso.trans_hom, Category.assoc] using
    originalKernelLocalUnitFrameIso_inclusion s M U
      (originalCoefficientRestrictionIso M U τ hτ ≪≫ v)

private theorem originalKernelLocalIdealIso_inv_inclusion
    (s : D ⟶ X) [IsClosedImmersion s]
    (M : X.Modules) (U : X.Opens)
    (τ : Γ(M, U)) (hτ : Scheme.Modules.IsFrameOn τ U)
    (V : U.toScheme.Opens) (a : Γ(s.ker.toModules, U.ι ''ᵁ V)) :
    (insertionSequence s M).f.app (U.ι ''ᵁ V)
        ((originalKernelLocalIdealIso s M U τ hτ).inv.app V a) =
      (show Γ(X, U.ι ''ᵁ V) from s.ker.toModulesι.app (U.ι ''ᵁ V) a) •
        M.presheaf.map (homOfLE (U.ι_image_le V)).op τ := by
  let e := originalKernelLocalIdealIso s M U τ hτ
  let t := originalCoefficientRestrictionIso M U τ hτ
  have h : e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map (insertionSequence s M).f =
      (Scheme.Modules.restrictFunctor U.ι).map s.ker.toModulesι ≫ t.inv := by
    have h' := congrArg (fun f => e.inv ≫ f ≫ t.inv)
      (originalKernelLocalIdealIso_inclusion s M U τ hτ)
    simpa only [e, t, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using h'.symm
  have h' := congrArg (fun f => f.app V a) h
  change _ = (originalCoefficientRestrictionIso M U τ hτ).inv.app V
      (s.ker.toModulesι.app (U.ι ''ᵁ V) a) at h'
  exact h'.trans (originalCoefficientRestrictionIso_inv_app M U τ hτ V _)

private noncomputable local instance originalKernelIsoPresheafMonoidal :
    MonoidalCategory (PresheafOfModules.{0} X.ringCatSheaf.val) :=
  PresheafOfModules.monoidalCategory (R := X.presheaf)

private theorem originalKernelIsoLeftUnit_tmul (M : X.Modules) (W : X.Opens)
    (a : Γ(X, W)) (b : Γ(M, W)) :
    (sheafTensorLeftUnitIso M).hom.app W
      (sheafTensorSection (SheafOfModules.unit X.ringCatSheaf) M W
        (a ⊗ₜ[Γ(X, W)] b)) = a • b := by
  let A := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)
  have h :
      sheafTensorHomEquiv (SheafOfModules.unit X.ringCatSheaf) M M
        (sheafTensorLeftUnitIso M).hom =
      (MonoidalCategory.leftUnitor M.val).hom := by
    change A.homEquiv _ M
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
        (MonoidalCategory.leftUnitor M.val).hom ≫ A.counit.app M) = _
    exact (A.homEquiv _ M).apply_symm_apply
      (MonoidalCategory.leftUnitor M.val).hom
  rw [sheafTensorSection_post, h]
  change (MonoidalCategory.leftUnitor (M.val.obj (op W))).hom
      (a ⊗ₜ[Γ(X, W)] b) = a • b
  exact ModuleCat.MonoidalCategory.leftUnitor_hom_apply a b

private theorem originalKernelMap_inclusion_tmul
    (s : D ⟶ X) [IsClosedImmersion s] (M : X.Modules)
    (W : X.Opens) (a : Γ(s.ker.toModules, W)) (b : Γ(M, W)) :
    (insertionSequence s M).f.app W
      ((originalIdealTensorKernelMap s M).app W
        (sheafTensorSection s.ker.toModules M W (a ⊗ₜ[Γ(X, W)] b))) =
      (show Γ(X, W) from s.ker.toModulesι.app W a) • b := by
  have h := congrArg (fun f => f.app W
    (sheafTensorSection s.ker.toModules M W (a ⊗ₜ[Γ(X, W)] b)))
      (originalIdealTensorKernelMap_inclusion s M)
  change _ = (sheafTensorLeftUnitIso M).hom.app W
      ((sheafTensorMap s.ker.toModulesι (𝟙 M)).app W
        (sheafTensorSection s.ker.toModules M W (a ⊗ₜ[Γ(X, W)] b))) at h
  rw [sheafTensorSection_map] at h
  exact h.trans (originalKernelIsoLeftUnit_tmul M W _ b)

private theorem originalKernelMap_local_inverse
    (s : D ⟶ X) [IsClosedImmersion s] (M : X.Modules) (U : X.Opens)
    (τ : Γ(M, U)) (hτ : Scheme.Modules.IsFrameOn τ U)
    (V : U.toScheme.Opens) (a : Γ(s.ker.toModules, U.ι ''ᵁ V)) :
    (originalIdealTensorKernelMap s M).app (U.ι ''ᵁ V)
      (sheafTensorSection s.ker.toModules M (U.ι ''ᵁ V)
        (a ⊗ₜ[Γ(X, U.ι ''ᵁ V)]
          M.presheaf.map (homOfLE (U.ι_image_le V)).op τ)) =
      (originalKernelLocalIdealIso s M U τ hτ).inv.app V a := by
  apply kernel_ι_app_injective
    ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app M) (U.ι ''ᵁ V)
  exact (originalKernelMap_inclusion_tmul s M _ a _).trans
    (originalKernelLocalIdealIso_inv_inclusion s M U τ hτ V a).symm

private theorem originalKernelMap_bijective_on_frame_image
    (s : D ⟶ X) [IsClosedImmersion s] (M : X.Modules)
    (hI : LocallyRankOne s.ker.toModules) (hM : LocallyRankOne M)
    (U : X.Opens) (a : Γ(s.ker.toModules, U))
    (ha : Scheme.Modules.IsFrameOn a U)
    (τ : Γ(M, U)) (hτ : Scheme.Modules.IsFrameOn τ U)
    (V : U.toScheme.Opens) :
    Function.Bijective ((originalIdealTensorKernelMap s M).app (U.ι ''ᵁ V)) := by
  let W := U.ι ''ᵁ V
  let aW := s.ker.toModules.presheaf.map (homOfLE (U.ι_image_le V)).op a
  let τW := M.presheaf.map (homOfLE (U.ι_image_le V)).op τ
  let g : Γ(X, W) → Γ(sheafTensor s.ker.toModules M, W) :=
    fun r => r • sheafTensorSection s.ker.toModules M W (aW ⊗ₜ[Γ(X, W)] τW)
  let j : Γ(X, W) → Γ(s.ker.toModules, W) := fun r => r • aW
  let e := originalKernelLocalIdealIso s M U τ hτ
  have hg : Function.Bijective g := by
    have h := (originalTensorFrame_isFrameOn hI hM a τ ha hτ)
      (U.ι_image_le V) (U.ι_image_le V)
    rw [originalTensorSection_restrict] at h
    exact h
  have hj : Function.Bijective j := ha (U.ι_image_le V) (U.ι_image_le V)
  have he : Function.Bijective (e.inv.app V) :=
    ConcreteCategory.bijective_of_isIso (e.inv.app V)
  have hcomm (r : Γ(X, W)) :
      (originalIdealTensorKernelMap s M).app W (g r) = e.inv.app V (j r) := by
    change (originalIdealTensorKernelMap s M).app W
      (r • sheafTensorSection s.ker.toModules M W (aW ⊗ₜ[Γ(X, W)] τW)) = _
    rw [← map_smul, TensorProduct.smul_tmul']
    exact originalKernelMap_local_inverse s M U τ hτ V (j r)
  constructor
  · intro x y hxy
    obtain ⟨r, rfl⟩ := hg.2 x
    obtain ⟨t, rfl⟩ := hg.2 y
    exact congrArg g (hj.1 (he.1 ((hcomm r).symm.trans (hxy.trans (hcomm t)))))
  · intro z
    obtain ⟨b, rfl⟩ := he.2 z
    obtain ⟨r, rfl⟩ := hj.2 b
    exact ⟨g r, hcomm r⟩

private theorem originalCoordinates_frame (M : X.Modules) (U : X.Opens)
    (A : ModuleTrivialOn M U) :
    Scheme.Modules.IsFrameOn ((A.e U le_rfl).symm 1) U := by
  intro W hW _
  have hres : M.presheaf.map (homOfLE hW).op ((A.e U le_rfl).symm 1) =
      (A.e W hW).symm 1 := by
    simpa only [ArithCoh.Geom.resO, map_one] using
      ArithCoh.RelativeCanonical.ModuleTrivialOn.symm_res A U W le_rfl hW (1 : Γ(X, U))
  rw [hres]
  have he (r : Γ(X, W)) : (A.e W hW) (r • (A.e W hW).symm 1) = r := by
    rw [map_smul, LinearEquiv.apply_symm_apply]
    exact mul_one r
  constructor
  · intro r t h
    exact (he r).symm.trans ((congrArg (A.e W hW) h).trans (he t))
  · intro z
    exact ⟨A.e W hW z, (A.e W hW).injective (he _)⟩

/-- The already constructed original multiplication kernel map is an
isomorphism when the original ideal and coefficient are line sheaves. -/
theorem originalIdealTensorKernelMap_isIso
    (s : D ⟶ X) [IsClosedImmersion s] (M : X.Modules)
    (hI : LocallyRankOne s.ker.toModules) (hM : LocallyRankOne M) :
    IsIso (originalIdealTensorKernelMap s M) := by
  classical
  have hI0 := hI
  have hM0 := hM
  choose UI hxI tI using hI0
  choose UM hxM tM using hM0
  let U : X → X.Opens := fun x => UI x ⊓ UM x
  let A (x : X) : ModuleTrivialOn s.ker.toModules (U x) :=
    (lineCoordinatesOfRestrictionIso (tI x).some).mono inf_le_left
  let B (x : X) : ModuleTrivialOn M (U x) :=
    (lineCoordinatesOfRestrictionIso (tM x).some).mono inf_le_right
  have hU : (⨆ x, U x) = ⊤ := by
    apply top_unique
    intro x hx
    exact Opens.mem_iSup.mpr ⟨x, hxI x, hxM x⟩
  apply sheafMap_isIso_of_cover U hU
  intro x W hW
  have himage : (U x).ι ''ᵁ ((U x).ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hW]
  rw [← himage]
  exact originalKernelMap_bijective_on_frame_image s M hI hM (U x)
    (((A x).e (U x) le_rfl).symm 1)
    (originalCoordinates_frame s.ker.toModules (U x) (A x))
    (((B x).e (U x) le_rfl).symm 1)
    (originalCoordinates_frame M (U x) (B x)) ((U x).ι ⁻¹ᵁ W)

/-- The isomorphism has exactly the checked kernel-lift map as its forward map. -/
def originalIdealTensorKernelIso
    (s : D ⟶ X) [IsClosedImmersion s] (M : X.Modules)
    (hI : LocallyRankOne s.ker.toModules) (hM : LocallyRankOne M) :
    sheafTensor s.ker.toModules M ≅ twistDown s M := by
  letI := originalIdealTensorKernelMap_isIso s M hI hM
  exact asIso (originalIdealTensorKernelMap s M)

/-- Literal original ideal multiplication remains the complete inclusion. -/
theorem originalIdealTensorKernelIso_inclusion
    (s : D ⟶ X) [IsClosedImmersion s] (M : X.Modules)
    (hI : LocallyRankOne s.ker.toModules) (hM : LocallyRankOne M) :
    (originalIdealTensorKernelIso s M hI hM).hom ≫ (insertionSequence s M).f =
      sheafTensorMap s.ker.toModulesι (𝟙 M) ≫ (sheafTensorLeftUnitIso M).hom :=
  originalIdealTensorKernelMap_inclusion s M

end ArithCoh.Archimedean.ThetaFamily
