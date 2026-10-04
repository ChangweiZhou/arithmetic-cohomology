module

public import RequestProject.DRR.Divisor.NormLine
public import RequestProject.RelativeCanonical.TensorLocalFrames
public import RequestProject.RelativeCanonical.IdealSections

/-!
# CUBE-H4: `N(-D) ≅ 𝒪(-D) ⊗ N`

Let `ι : D ⟶ X` be a closed immersion and `N` a line bundle on `X`. Write
`𝒪(-D) := ker(𝒪_X ⟶ ι_* ι^* 𝒪_X)`, which is the ideal sheaf `I_D` (`twistDownUnitIso`), and
`N(-D) := ker(N ⟶ ι_* ι^* N)`.

* `twistDownTensorIso`: `𝒪(-D) ⊗ N ≅ N(-D)`, induced by multiplication, with the actual sheaf tensor
  product.
* `twistDownIdealTensorIso`: `I_D ⊗ N ≅ N(-D)`.
* `locallyRankOne_twistDown`: `N(-D)` is a line bundle when `N` is and `I_D` is.

Ingredients:
* `kernel_ι_app_injective`, `exists_kernel_section`: sections of a kernel of `𝒪_X`-modules are the
  kernel of the map on sections.
* `unit_app_smul_eq_zero`: the unit kills `a • s` whenever `ι^♯ a = 0`, since `ι_* ι^* N` is an
  `𝒪_X`-module through `ι^♯`.
* `app_coord_eq_zero_of_unit_app_eq_zero` (**frame lemma**). On an open `U` with
  `t : N|_U ≅ 𝒪_U`, if a section of `N` dies in `ι_* ι^* N` then `ι^♯` kills its `t`-coordinate.
  The proof uses only:
  - the two factorisations of the unit of `(ι⁻¹U).ι ≫ ι = ι ∣_ U ≫ U.ι` (`exists_unit_factor`);
  - the restriction/pullback coherence;
  - the case `N = 𝒪` (`unit_app_unit_comp`).
* `idealMulKernel_app_bijective`: the sectionwise multiplication `Γ(𝒪(-D), W) ⊗ Γ(N, W) ⟶
  Γ(N(-D), W)` is bijective on every open `W` of a trivialising open. Then
  `sheafificationMap_isIso_of_cover` applies.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

set_option quotPrecheck false in
/-- The unit `F ⟶ f_* f^* F` of the actual pullback/pushforward adjunction. -/
local notation "η" f => (Scheme.Modules.pullbackPushforwardAdjunction f).unit

section KernelSections

variable {Y : Scheme.{u}} {M N : Y.Modules} (φ : M ⟶ N)

/-- **Sections of a kernel inject into sections of the source.** -/
theorem kernel_ι_app_injective (W : Y.Opens) : Function.Injective ((kernel.ι φ).app W) := by
  let E := Scheme.Modules.toPresheafOfModules Y ⋙
    PresheafOfModules.evaluation Y.ringCatSheaf.val (op W)
  have h : E.map (kernel.ι φ) = (PreservesKernel.iso E φ).hom ≫ kernel.ι (E.map φ) := by
    rw [PreservesKernel.iso_hom, kernelComparison_comp_ι]
  have hι : Function.Injective (kernel.ι (E.map φ)) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  intro a b hab
  have hab' : (kernel.ι (E.map φ)) ((PreservesKernel.iso E φ).hom a) =
      (kernel.ι (E.map φ)) ((PreservesKernel.iso E φ).hom b) := by
    change ((PreservesKernel.iso E φ).hom ≫ kernel.ι (E.map φ)) a =
      ((PreservesKernel.iso E φ).hom ≫ kernel.ι (E.map φ)) b
    rw [← h]
    exact hab
  exact (ConcreteCategory.bijective_of_isIso (PreservesKernel.iso E φ).hom).1 (hι hab')

/-- **A section killed by `φ` comes from the kernel.** -/
theorem exists_kernel_section (W : Y.Opens) (x : Γ(M, W)) (hx : φ.app W x = 0) :
    ∃ y : Γ(kernel φ, W), (kernel.ι φ).app W y = x := by
  let E := Scheme.Modules.toPresheafOfModules Y ⋙
    PresheafOfModules.evaluation Y.ringCatSheaf.val (op W)
  have h : E.map (kernel.ι φ) = (PreservesKernel.iso E φ).hom ≫ kernel.ι (E.map φ) := by
    rw [PreservesKernel.iso_hom, kernelComparison_comp_ι]
  let z := (ModuleCat.kernelIsoKer (E.map φ)).inv (⟨x, hx⟩ : LinearMap.ker (E.map φ).hom)
  have hz : kernel.ι (E.map φ) z = x := by
    change ((ModuleCat.kernelIsoKer (E.map φ)).inv ≫ kernel.ι (E.map φ))
      (⟨x, hx⟩ : LinearMap.ker (E.map φ).hom) = x
    rw [ModuleCat.kernelIsoKer_inv_kernel_ι]
    rfl
  refine ⟨(PreservesKernel.iso E φ).inv z, ?_⟩
  change (E.map (kernel.ι φ)) ((PreservesKernel.iso E φ).inv z) = x
  rw [h]
  change kernel.ι (E.map φ)
    (((PreservesKernel.iso E φ).inv ≫ (PreservesKernel.iso E φ).hom) z) = x
  rw [Iso.inv_hom_id]
  exact hz

/-- Sections of the kernel are killed by `φ`. -/
theorem app_kernel_ι_app (W : Y.Opens) (y : Γ(kernel φ, W)) :
    φ.app W ((kernel.ι φ).app W y) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, kernel.condition]
  rfl

end KernelSections

section Smul

variable {X D : Scheme.{u}} (ι : D ⟶ X)

/-- Sections of `M.restrict U.ι` over `V` are sections of `M` over `U.ι ''ᵁ V`, with the same
module structure. -/
lemma restrict_smul (M : X.Modules) (U : X.Opens) (V : U.toScheme.Opens) (b : Γ(U.toScheme, V))
    (m : Γ(M.restrict U.ι, V)) :
    b • m = (show Γ(M, U.ι ''ᵁ V) from
      (show Γ(X, U.ι ''ᵁ V) from b) • (show Γ(M, U.ι ''ᵁ V) from m)) := by
  change ((U.ι.appIso V).inv b) • (show Γ(M, U.ι ''ᵁ V) from m) = _
  rw [Scheme.Opens.ι_appIso]
  rfl

/-- On `ι_* M`, a section `a` of `𝒪_X` acts through `ι^♯ a`. -/
lemma pushforward_smul (M : D.Modules) (W : X.Opens) (a : Γ(X, W))
    (m : Γ((Scheme.Modules.pushforward ι).obj M, W)) :
    a • m = (show Γ(M, ι ⁻¹ᵁ W) from (ι.app W a) • (show Γ(M, ι ⁻¹ᵁ W) from m)) := rfl

/-- **The unit kills the ideal.** If `ι^♯ a = 0` then `η_N (a • s) = 0`. -/
lemma unit_app_smul_eq_zero (N : X.Modules) (W : X.Opens) (a : Γ(X, W)) (ha : ι.app W a = 0)
    (s : Γ(N, W)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app N).app W (a • s) = 0 := by
  rw [Scheme.Modules.Hom.app_smul, pushforward_smul, ha, zero_smul]

end Smul

section Frame

variable {X D : Scheme.{u}} (ι : D ⟶ X)

/-- An isomorphism of `𝒪_X`-modules is injective on sections. -/
lemma app_injective_of_isIso {Y : Scheme.{u}} {M N : Y.Modules} (f : M ⟶ N) (hf : IsIso f)
    (W : Y.Opens) : Function.Injective (f.app W) :=
  (ConcreteCategory.bijective_of_isIso (f.app W)).1

/-- **Frame lemma, vanishing direction.** Let `t : N|_U ≅ 𝒪_U`. If a section `s` of `N` over `W`
dies in `ι_* ι^* N`, then `ι^♯` kills the `t`-coordinate of `s` on `U.ι ''ᵁ (U.ι ⁻¹ᵁ W)`. -/
theorem app_coord_eq_zero_of_unit_app_eq_zero (N : X.Modules) (U : X.Opens)
    (t : N.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) (W : X.Opens)
    (s : Γ(N, W)) (hs : ((η ι).app N).app W s = 0) :
    ι.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ W)) ((t.hom.app (U.ι ⁻¹ᵁ W)
      (N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s) : Γ(X, U.ι ''ᵁ (U.ι ⁻¹ᵁ W)))) =
        0 := by
  obtain ⟨e₁, he₁, h₁⟩ := exists_unit_factor (ι ∣_ U) U.ι ((ι ⁻¹ᵁ U).ι ≫ ι)
    (morphismRestrict_ι ι U) N
  obtain ⟨e₂, he₂, h₂⟩ := exists_unit_factor (ι ⁻¹ᵁ U).ι ι ((ι ⁻¹ᵁ U).ι ≫ ι) rfl N
  have hsq := congrArg (fun f => f.app W s) (h₂.symm.trans h₁)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hsq
  rw [hs, map_zero, map_zero] at hsq
  -- The unit of `ι ∣_ U` at `U.ι^* N` kills the image of `s`.
  have h1 : ((η (ι ∣_ U)).app ((Scheme.Modules.pullback U.ι).obj N)).app (U.ι ⁻¹ᵁ W)
      (((η U.ι).app N).app W s) = 0 := by
    apply app_injective_of_isIso e₁ he₁ W
    rw [map_zero]
    exact hsq.symm
  rw [← ArithCoh.SerreLambda.pullbackUnit_restrict U.ι N, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, Scheme.Modules.restrictAdjunction_unit_app_app,
    Scheme.Modules.pushforward_map_app] at h1
  have h1' : ((η (ι ∣_ U)).app ((Scheme.Modules.pullback U.ι).obj N)).app (U.ι ⁻¹ᵁ W)
      (((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app N).app
        (U.ι ⁻¹ᵁ W) (N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s)) = 0 := h1
  -- Transport along `τ : U.ι^* N ≅ 𝒪_U`.
  have hnat := congrArg
    (fun f => f.app (U.ι ⁻¹ᵁ W) (((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app N).app
      (U.ι ⁻¹ᵁ W) (N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s)))
    ((η (ι ∣_ U)).naturality ((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app N ≫ t.hom))
  simp only [Functor.id_map, Functor.comp_map, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply] at hnat
  rw [h1', map_zero] at hnat
  have hτ : ((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app N).app (U.ι ⁻¹ᵁ W)
      (((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app N).app (U.ι ⁻¹ᵁ W)
        (N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s)) =
      N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, ← NatTrans.comp_app,
      Iso.hom_inv_id]
    rfl
  have hnat' : ((η (ι ∣_ U)).app (SheafOfModules.unit U.toScheme.ringCatSheaf)).app (U.ι ⁻¹ᵁ W)
      (t.hom.app (U.ι ⁻¹ᵁ W) (N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s)) = 0 := by
    rw [← hτ]
    exact hnat
  -- At `𝒪_U` the unit is the structure map of `ι ∣_ U`.
  have h2 := congrArg (fun f => f.app (U.ι ⁻¹ᵁ W)
      (t.hom.app (U.ι ⁻¹ᵁ W) (N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s)))
    (unit_app_unit_comp (ι ∣_ U))
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h2
  have h3 : (ι ∣_ U).app (U.ι ⁻¹ᵁ W) ((t.hom.app (U.ι ⁻¹ᵁ W)
      (N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s) : Γ(U.toScheme, U.ι ⁻¹ᵁ W))) =
        0 := by
    refine h2.symm.trans ?_
    refine (congrArg _ hnat').trans ?_
    exact map_zero _
  rw [morphismRestrict_app, CommRingCat.comp_apply] at h3
  have hinj := ConcreteCategory.bijective_of_isIso
    (D.presheaf.map (eqToHom (image_morphismRestrict_preimage ι U (U.ι ⁻¹ᵁ W))).op)
  exact hinj.1 (h3.trans (map_zero _).symm)

end Frame

section TensorIso

open MonoidalCategory
open scoped TensorProduct

variable {X D : Scheme.{0}} (ι : D ⟶ X)

noncomputable local instance : MonoidalCategory (PresheafOfModules.{0} X.ringCatSheaf.val) :=
  PresheafOfModules.monoidalCategory (R := X.presheaf)

/-- `ι^♯` kills `𝒪(-D) = ker(𝒪_X ⟶ ι_* ι^* 𝒪_X)`. -/
lemma app_twistDownUnit (W : X.Opens)
    (f : Γ(twistDown ι (SheafOfModules.unit X.ringCatSheaf), W)) :
    ι.app W ((kernel.ι ((η ι).app (SheafOfModules.unit X.ringCatSheaf))).app W f) = 0 := by
  have h := congrArg (fun g => Scheme.Modules.Hom.app (X := X) g W
    ((kernel.ι ((η ι).app (SheafOfModules.unit X.ringCatSheaf))).app W f)) (unit_app_unit_comp ι)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
  rw [app_kernel_ι_app, map_zero] at h
  exact h.symm

/-- A section of `𝒪_X` killed by `ι^♯` is a section of `𝒪(-D)`. -/
lemma exists_twistDownUnit_section (W : X.Opens) (a : Γ(X, W)) (ha : ι.app W a = 0) :
    ∃ f : Γ(twistDown ι (SheafOfModules.unit X.ringCatSheaf), W),
      (kernel.ι ((η ι).app (SheafOfModules.unit X.ringCatSheaf))).app W f =
        (show Γ(SheafOfModules.unit X.ringCatSheaf, W) from a) := by
  apply exists_kernel_section
  have h := congrArg (fun g => Scheme.Modules.Hom.app (X := X) g W
    (show Γ(SheafOfModules.unit X.ringCatSheaf, W) from a)) (unit_app_unit_comp ι)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
  have h' := h.trans ha
  exact app_injective_of_isIso _ inferInstance W (h'.trans (map_zero _).symm)

variable (N : X.Modules)

/-- **The multiplication `𝒪(-D) ⊗ N ⟶ N`** on the sectionwise tensor presheaf. -/
def idealMulPresheaf :
    PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
      (twistDown ι (SheafOfModules.unit X.ringCatSheaf)).val N.val ⟶ N.val :=
  PresheafOfModules.Monoidal.tensorHom
    (kernel.ι ((η ι).app (SheafOfModules.unit X.ringCatSheaf))).val (𝟙 N.val) ≫ (λ_ N.val).hom

lemma idealMulPresheaf_tmul (W : X.Opens)
    (f : Γ(twistDown ι (SheafOfModules.unit X.ringCatSheaf), W)) (s : Γ(N, W)) :
    (idealMulPresheaf ι N).app (op W)
      (show (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
        (twistDown ι (SheafOfModules.unit X.ringCatSheaf)).val N.val).obj (op W) from
          f ⊗ₜ[Γ(X, W)] s) =
      (show Γ(N, W) from ((show Γ(X, W) from
        (kernel.ι ((η ι).app (SheafOfModules.unit X.ringCatSheaf))).app W f) • s)) := rfl

/-- The multiplication lands in `N(-D)`: its composite with the unit vanishes. -/
lemma idealMulPresheaf_comp_unit :
    idealMulPresheaf ι N ≫ ((η ι).app N).val = 0 := by
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro f s
  change ((η ι).app N).app W.unop ((show Γ(X, W.unop) from
    (kernel.ι ((η ι).app (SheafOfModules.unit X.ringCatSheaf))).app W.unop f) • s) = 0
  exact unit_app_smul_eq_zero ι N W.unop _ (app_twistDownUnit ι W.unop f) s

/-- **The multiplication `𝒪(-D) ⊗ N ⟶ N(-D)`** on the sectionwise tensor presheaf. -/
def idealMulKernel :
    PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
      (twistDown ι (SheafOfModules.unit X.ringCatSheaf)).val N.val ⟶ (twistDown ι N).val :=
  kernel.lift ((η ι).app N).val (idealMulPresheaf ι N) (idealMulPresheaf_comp_unit ι N) ≫
    (PreservesKernel.iso (Scheme.Modules.toPresheafOfModules X) ((η ι).app N)).inv

lemma idealMulKernel_comp_ι :
    idealMulKernel ι N ≫ (kernel.ι ((η ι).app N)).val = idealMulPresheaf ι N := by
  have h : (PreservesKernel.iso (Scheme.Modules.toPresheafOfModules X) ((η ι).app N)).inv ≫
      (Scheme.Modules.toPresheafOfModules X).map (kernel.ι ((η ι).app N)) =
      kernel.ι ((Scheme.Modules.toPresheafOfModules X).map ((η ι).app N)) := by
    rw [Iso.inv_comp_eq, PreservesKernel.iso_hom, kernelComparison_comp_ι]
  rw [idealMulKernel, Category.assoc]
  erw [h]
  exact kernel.lift_ι _ _ _

section FrameData

variable (U : X.Opens) (t : N.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- `t` on sections over `U.ι ''ᵁ V`, as a `Γ(X, U.ι ''ᵁ V)`-linear equivalence. -/
def frameEquiv (V : U.toScheme.Opens) : Γ(N, U.ι ''ᵁ V) ≃ₗ[Γ(X, U.ι ''ᵁ V)] Γ(X, U.ι ''ᵁ V) where
  toFun x := t.hom.app V x
  invFun y := t.inv.app V y
  map_add' := map_add _
  map_smul' a x := by
    have h := Scheme.Modules.Hom.app_smul t.hom (U := V) (show Γ(U.toScheme, V) from a)
      (show Γ(N.restrict U.ι, V) from x)
    rw [restrict_smul] at h
    exact h
  left_inv x := by
    change (t.hom.app V ≫ t.inv.app V) x = x
    rw [← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id]
    rfl
  right_inv y := by
    change (t.inv.app V ≫ t.hom.app V) y = y
    rw [← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id]
    rfl

omit N in
lemma le_image_preimage (W : X.Opens) (hW : W ≤ U) : W ≤ U.ι ''ᵁ (U.ι ⁻¹ᵁ W) := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact le_inf hW le_rfl

omit N U in
/-- Restricting along two inclusions of equal opens is the identity. -/
lemma presheaf_map_map {M : X.Modules} {A B : X.Opens} (h₁ : A ≤ B) (h₂ : B ≤ A)
    (x : Γ(M, A)) : M.presheaf.map (homOfLE h₁).op (M.presheaf.map (homOfLE h₂).op x) = x := by
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
    show homOfLE h₁ ≫ homOfLE h₂ = 𝟙 A from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id]
  rfl

omit N U in
lemma ring_map_map {A B : X.Opens} (h₁ : A ≤ B) (h₂ : B ≤ A) (x : Γ(X, A)) :
    X.presheaf.map (homOfLE h₁).op (X.presheaf.map (homOfLE h₂).op x) = x := by
  rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
    show homOfLE h₁ ≫ homOfLE h₂ = 𝟙 A from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id]
  rfl

variable (W : X.Opens) (hW : W ≤ U)

/-- The `t`-frame of `N` over `W ≤ U`. -/
def frameSection : Γ(N, W) :=
  N.presheaf.map (homOfLE (le_image_preimage U W hW)).op ((frameEquiv N U t (U.ι ⁻¹ᵁ W)).symm 1)

/-- The `t`-coordinate of a section over `W ≤ U`. -/
def frameCoord (s : Γ(N, W)) : Γ(X, W) :=
  X.presheaf.map (homOfLE (le_image_preimage U W hW)).op
    (frameEquiv N U t (U.ι ⁻¹ᵁ W) (N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s))

/-- **Every section over `W` is its coordinate times the frame.** -/
lemma frameCoord_smul_frameSection (s : Γ(N, W)) :
    frameCoord N U t W hW s • frameSection N U t W hW = s := by
  rw [frameCoord, frameSection, ← Scheme.Modules.map_smul, ← LinearEquiv.map_smul, smul_eq_mul,
    mul_one, LinearEquiv.symm_apply_apply, presheaf_map_map]

/-- **The coordinate of `a • frame` is `a`.** -/
lemma frameCoord_smul (a : Γ(X, W)) :
    frameCoord N U t W hW (a • frameSection N U t W hW) = a := by
  rw [frameCoord, frameSection, Scheme.Modules.map_smul, presheaf_map_map, LinearEquiv.map_smul,
    LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one, ring_map_map]

/-- Every element of `Γ(𝒪(-D), W) ⊗ Γ(N, W)` is `f ⊗ frame`. -/
lemma exists_eq_tmul_frameSection
    (x : Γ(twistDown ι (SheafOfModules.unit X.ringCatSheaf), W) ⊗[Γ(X, W)] Γ(N, W)) :
    ∃ f, x = f ⊗ₜ frameSection N U t W hW := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
  | tmul f s =>
    refine ⟨frameCoord N U t W hW s • f, ?_⟩
    conv_lhs => rw [← frameCoord_smul_frameSection N U t W hW s]
    rw [TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨f, rfl⟩ := hx
    obtain ⟨g, rfl⟩ := hy
    exact ⟨f + g, (TensorProduct.add_tmul _ _ _).symm⟩

include t hW in
/-- **Local bijectivity.** Over an open `W` inside a trivialising open `U` of `N`, the
multiplication `Γ(𝒪(-D), W) ⊗ Γ(N, W) ⟶ Γ(N(-D), W)` is bijective. -/
theorem idealMulKernel_app_bijective :
    Function.Bijective ((idealMulKernel ι N).app (op W)) := by
  have hκ : ∀ x, (kernel.ι ((η ι).app N)).app W ((idealMulKernel ι N).app (op W) x) =
      (idealMulPresheaf ι N).app (op W) x := fun x =>
    congrArg (fun g => g.app (op W) x) (idealMulKernel_comp_ι ι N)
  constructor
  · intro x y hxy
    obtain ⟨f, rfl⟩ := exists_eq_tmul_frameSection ι N U t W hW x
    obtain ⟨g, rfl⟩ := exists_eq_tmul_frameSection ι N U t W hW y
    have h := congrArg ((kernel.ι ((η ι).app N)).app W) hxy
    rw [hκ, hκ, idealMulPresheaf_tmul, idealMulPresheaf_tmul] at h
    have h' := congrArg (frameCoord N U t W hW) h
    rw [frameCoord_smul, frameCoord_smul] at h'
    rw [kernel_ι_app_injective _ W h']
  · intro y
    have hs := app_kernel_ι_app ((η ι).app N) W y
    have hc := app_coord_eq_zero_of_unit_app_eq_zero ι N U t W _ hs
    have hb : ι.app W (frameCoord N U t W hW ((kernel.ι ((η ι).app N)).app W y)) = 0 := by
      have hnat := congrArg (fun g => g (frameEquiv N U t (U.ι ⁻¹ᵁ W)
          (N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op
            ((kernel.ι ((η ι).app N)).app W y))))
        (ι.naturality (homOfLE (le_image_preimage U W hW)).op)
      simp only [CommRingCat.comp_apply] at hnat
      rw [frameCoord, hnat]
      exact (congrArg _ hc).trans (map_zero _)
    obtain ⟨f, hf⟩ := exists_twistDownUnit_section ι W _ hb
    refine ⟨f ⊗ₜ[Γ(X, W)] frameSection N U t W hW, ?_⟩
    apply kernel_ι_app_injective _ W
    rw [hκ, idealMulPresheaf_tmul, hf, frameCoord_smul_frameSection]

end FrameData

/-- The multiplication becomes an isomorphism after sheafification. -/
theorem idealMulKernel_sheafify_isIso (hN : LocallyRankOne N) :
    IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
      (idealMulKernel ι N)) := by
  choose U hxU t using hN
  have hU : (⨆ x, U x) = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, hxU x⟩
  exact sheafificationMap_isIso_of_cover U hU (idealMulKernel ι N)
    (fun x W hW => idealMulKernel_app_bijective ι N (U x) (t x).some W hW)

/-- **CUBE-H4. `N(-D) ≅ 𝒪(-D) ⊗ N`** for a line bundle `N`, with `𝒪(-D) = ker(𝒪_X ⟶ ι_* ι^* 𝒪_X)`.
The isomorphism is induced by multiplication. -/
def twistDownTensorIso (hN : LocallyRankOne N) :
    sheafTensor (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N ≅ twistDown ι N :=
  haveI := idealMulKernel_sheafify_isIso ι N hN
  asIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map (idealMulKernel ι N)) ≪≫
    sheafifyUnderlyingIso (twistDown ι N)

/-- **`N(-D) ≅ I_D ⊗ N`** with the actual ideal sheaf of `D`. -/
def twistDownIdealTensorIso (hN : LocallyRankOne N) :
    sheafTensor (immersionIdealSheaf ι) N ≅ twistDown ι N :=
  sheafTensorIso (twistDownUnitIso ι).symm (Iso.refl N) ≪≫ twistDownTensorIso ι N hN

/-- **`N(-D)` is a line bundle** when `N` is and `D` is an effective Cartier divisor. -/
theorem locallyRankOne_twistDown (hI : LocallyRankOne (immersionIdealSheaf ι))
    (hN : LocallyRankOne N) : LocallyRankOne (twistDown ι N) :=
  locallyRankOne_of_iso (twistDownIdealTensorIso ι N hN).symm
    (sheafTensor_locallyRankOne _ _ hI hN)

end TensorIso

end ArithCoh.DRR.Divisor
