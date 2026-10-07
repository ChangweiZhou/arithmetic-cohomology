module

public import RequestProject.ClosedImmersion.ExactPushforward
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Sectionwise criteria for morphisms of `𝒪_X`-modules

General facts about the actual category `X.Modules`, stated on sections.

* `epi_of_locally_surjective`, `locally_surjective_of_epi`: a morphism is an epimorphism iff it is
  locally surjective on sections.
* `kernel_ι_app_injective`, `exists_kernel_section`, `app_kernel_ι_app`: sections of a kernel are
  the kernel of the map on sections.
* `app_injective_of_mono`, `mono_of_app_injective`: a morphism is a monomorphism iff it is
  injective on all sections.
* `exists_app_eq_of_shortExact`: a short exact sequence is left exact on sections.
* **`shortExact_of_sections`**: a composable pair which is injective on sections, exact on sections
  in the middle, and locally surjective is short exact.

These were previously proved inside the CUBE-H divisor files. They live here so that generic
projective modules can use them without importing the divisor stack.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ArithCoh.ProjectiveFiniteness

local instance moduleSectionsHasSheafify {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) : HasSheafify J AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := J) (D := AddCommGrpCat.{u})

local instance moduleSectionsHasWeakSheafify {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) : HasWeakSheafify J AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

section LocalSurjectivity

variable {X : Scheme.{u}}

/-- **Locally surjective morphisms of `𝒪_X`-modules are epimorphisms.** -/
theorem epi_of_locally_surjective {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ (U : X.Opens) (t : Γ(N, U)) (x : X), x ∈ U →
      ∃ (V : X.Opens) (hVU : V ≤ U), x ∈ V ∧
        ∃ s : Γ(M, V), φ.app V s = N.presheaf.map (homOfLE hVU).op t) :
    Epi φ := by
  apply (SheafOfModules.toSheaf.{u} X.ringCatSheaf).epi_of_epi_map
  apply (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u}
    ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).map φ)).1
  apply (TopCat.Presheaf.isLocallySurjective_iff _).2
  intro U t x hx
  obtain ⟨V, hVU, hxV, s, hs⟩ := h U t x hx
  exact ⟨V, homOfLE hVU, ⟨s, hs⟩, hxV⟩

/-- **Epimorphisms of `𝒪_X`-modules are locally surjective.** -/
theorem locally_surjective_of_epi {M N : X.Modules} (φ : M ⟶ N) [Epi φ] (U : X.Opens)
    (t : Γ(N, U)) (x : X) (hx : x ∈ U) :
    ∃ (V : X.Opens) (hVU : V ≤ U), x ∈ V ∧
      ∃ s : Γ(M, V), φ.app V s = N.presheaf.map (homOfLE hVU).op t := by
  haveI := ArithCoh.ClosedImmersion.modulesToAb_preservesFiniteColimits X
  have hφ : Epi ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).map φ) := inferInstance
  have hls := (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} _).2 hφ
  obtain ⟨V, i, ⟨s, hs⟩, hxV⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).1 hls U t x hx
  exact ⟨V, leOfHom i, hxV, s, hs⟩

end LocalSurjectivity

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

section Exactness

variable {Y : Scheme.{u}}

/-- A monomorphism of `𝒪_Y`-modules is injective on sections. -/
theorem app_injective_of_mono {M N : Y.Modules} (φ : M ⟶ N) [Mono φ] (W : Y.Opens) :
    Function.Injective (φ.app W) := by
  let E := Scheme.Modules.toPresheafOfModules Y ⋙
    PresheafOfModules.evaluation Y.ringCatSheaf.val (op W)
  have : Mono (E.map φ) := inferInstance
  exact (ModuleCat.mono_iff_injective _).mp this

/-- A morphism of `𝒪_Y`-modules injective on all sections is a monomorphism. -/
theorem mono_of_app_injective {M N : Y.Modules} (φ : M ⟶ N)
    (h : ∀ W : Y.Opens, Function.Injective (φ.app W)) : Mono φ where
  right_cancellation a b hab := by
    ext W x
    apply h W
    change (a.app W ≫ φ.app W) x = (b.app W ≫ φ.app W) x
    rw [← Scheme.Modules.Hom.comp_app, ← Scheme.Modules.Hom.comp_app, hab]

/-- **Short exact sequences are left exact on sections.** -/
theorem exists_app_eq_of_shortExact {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    (W : Y.Opens) (b : Γ(S.X₂, W)) (hb : S.g.app W b = 0) :
    ∃ a : Γ(S.X₁, W), S.f.app W a = b := by
  obtain ⟨z, hz⟩ := exists_kernel_section S.g W b hb
  let e : S.X₁ ≅ kernel S.g :=
    IsLimit.conePointUniqueUpToIso hS.fIsKernel (limit.isLimit _)
  have he : e.hom ≫ kernel.ι S.g = S.f :=
    IsLimit.conePointUniqueUpToIso_hom_comp hS.fIsKernel (limit.isLimit _)
      WalkingParallelPair.zero
  refine ⟨e.inv.app W z, ?_⟩
  rw [← hz, ← he]
  change ((e.inv ≫ e.hom ≫ kernel.ι S.g).app W) z = _
  rw [Iso.inv_hom_id_assoc]

/-- **Short exactness from sections.** If `f` is injective on sections, `g ∘ f = 0`, the sections
are exact in the middle, and `g` is locally surjective, then `0 → A → B → C → 0` is short exact. -/
theorem shortExact_of_sections (S : ShortComplex Y.Modules)
    (hf : ∀ W : Y.Opens, Function.Injective (S.f.app W))
    (hex : ∀ (W : Y.Opens) (b : Γ(S.X₂, W)), S.g.app W b = 0 → ∃ a, S.f.app W a = b)
    (hg : ∀ (U : Y.Opens) (t : Γ(S.X₃, U)) (x : Y), x ∈ U →
      ∃ (V : Y.Opens) (hVU : V ≤ U), x ∈ V ∧
        ∃ s : Γ(S.X₂, V), S.g.app V s = S.X₃.presheaf.map (homOfLE hVU).op t) :
    S.ShortExact := by
  haveI := mono_of_app_injective S.f hf
  haveI := epi_of_locally_surjective S.g hg
  refine ⟨?_⟩
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  apply epi_of_locally_surjective
  intro U t x hx
  refine ⟨U, le_rfl, hx, ?_⟩
  obtain ⟨a, ha⟩ := hex U ((kernel.ι S.g).app U t) (app_kernel_ι_app S.g U t)
  refine ⟨a, ?_⟩
  apply kernel_ι_app_injective S.g U
  change ((kernel.lift S.g S.f S.zero ≫ kernel.ι S.g).app U) a = _
  rw [kernel.lift_ι, ha]
  change _ = (kernel.ι S.g).app U ((kernel S.g).presheaf.map (𝟙 (op U)) t)
  rw [(kernel S.g).presheaf.map_id]
  rfl

end Exactness

end ArithCoh.ProjectiveFiniteness
