module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.TwistGeneration.InverseLineSectionMapCore
public import RequestProject.TwistGeneration.FiniteFrameSectionIdealCore
public import RequestProject.Faltings.Calculus.ImmersionIdealAffineModule


/-! The section-induced inverse-line map factors through the actual native zero
immersion ideal. The factor and its local generators preserve the literal ideal
inclusion. Proving this factor an isomorphism is a separate regularity step. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Faltings.Calculus
namespace ArithCoh.TwistGeneration

section Naturality
variable {X : Scheme.{0}} {F G : X.Modules}

/-- The actual module-sheaf map commutes with restriction of sections. -/
lemma moduleHom_res (f : F ⟶ G) {W V : X.Opens} (h : V ≤ W) (z : Γ(F, W)) :
    moduleRes G h (f.app W z) = f.app V (moduleRes F h z) :=
  (PresheafOfModules.naturality_apply f.val (homOfLE h).op z).symm

/-- Gluing commutes with the actual target sheaf morphism, retaining all maps. -/
lemma chartMap_postcompose {ι : Type} (U : ι → X.Opens) (g : ChartCocycle U)
    (hU : (⨆ i, U i) = ⊤) (f : F ⟶ G)
    (t : ∀ i, Γ(F, U i))
    (ht : ∀ i j, g.transition i j • moduleRes F inf_le_left (t i) =
      moduleRes F inf_le_right (t j))
    (u : ∀ i, Γ(G, U i))
    (hu : ∀ i j, g.transition i j • moduleRes G inf_le_left (u i) =
      moduleRes G inf_le_right (u j))
    (hmap : ∀ i, f.app (U i) (t i) = u i) :
    chartMap U g F hU t ht ≫ f = chartMap U g G hU u hu := by
  apply Scheme.Modules.hom_ext
  intro W
  ext z
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨G.presheaf, G.isSheaf⟩
    (fun i => W ⊓ U i) W (fun i => homOfLE inf_le_left)
    (chartMap_cover U hU W) _ _ (fun i => ?_)
  change moduleRes G inf_le_left (f.app W (chartMapSection U g F hU t ht W z)) =
    moduleRes G inf_le_left (chartMapSection U g G hU u hu W z)
  rw [moduleHom_res, chartMapSection_restrict, Scheme.Modules.Hom.app_smul,
    ← moduleHom_res, hmap, chartMapSection_restrict]

end Naturality

section IdealSections
variable {D X : Scheme.{0}} (i : D ⟶ X) (W : X.Opens)

/-- The same section comparison also preserves the inclusion in the forward direction. -/
lemma immersionIdealSectionsIso_hom_inclusion :
    (immersionIdealSectionsIso i W).hom ≫
      ModuleCat.ofHom (RingHom.ker (i.app W).hom).subtype =
    (SheafOfModules.evaluation X.ringCatSheaf (op W)).map (immersionIdealInclusion i) := by
  rw [← immersionIdealSectionsIso_inv_inclusion i W, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

/-- Evaluating the literal ideal inclusion gives the native kernel element. -/
lemma immersionIdealInclusion_app_eq (z : Γ(immersionIdealSheaf i, W)) :
    (immersionIdealInclusion i).app W z =
      ((immersionIdealSectionsIso i W).hom z : Γ(X, W)) :=
  (CategoryTheory.congr_fun (immersionIdealSectionsIso_hom_inclusion i W) z).symm

/-- The actual kernel inclusion is injective on every open's sections. -/
lemma immersionIdealInclusion_app_injective :
    Function.Injective ((immersionIdealInclusion i).app W) := by
  intro a b h
  apply (ConcreteCategory.bijective_of_isIso (immersionIdealSectionsIso i W).hom).1
  apply Subtype.ext
  exact (immersionIdealInclusion_app_eq i W a).symm.trans
    (h.trans (immersionIdealInclusion_app_eq i W b))

end IdealSections

section NativeZero
variable {X : Scheme.{0}} [X.IsSeparated] (L : X.Modules)
  (𝔘 : FiniteAffineCover X) (A : LineBundleAtlas L 𝔘) (s : Γ(L, ⊤))

/-- The original section coordinate belongs to the actual native zero-immersion kernel. -/
lemma lineSectionFrameCoordinate_mem_nativeKernel (j : 𝔘.ι) :
    lineSectionFrameCoordinate L 𝔘.U A s j ∈
      RingHom.ker ((finiteFrameSectionZeroImmersion L 𝔘 A s).app (𝔘.U j)).hom := by
  let i := finiteFrameSectionZeroImmersion L 𝔘 A s
  letI : IsClosedImmersion i := finiteFrameSectionZeroImmersion_isClosed L 𝔘 A s
  have hkernel : RingHom.ker (i.app (𝔘.U j)).hom =
      Ideal.span {lineSectionFrameCoordinate L 𝔘.U A s j} := by
    simpa only [i, Scheme.Hom.ker_apply, lineSectionCoordinateIdeal,
      lineSectionFrameCoordinate] using finiteFrameSectionZeroImmersion_ideal L 𝔘 A s j
  rw [hkernel]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- The native ideal section whose inclusion is the exact original local equation. -/
def nativeZeroIdealFrameSection (j : 𝔘.ι) :
    Γ(immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s), 𝔘.U j) :=
  (immersionIdealSectionsIso (finiteFrameSectionZeroImmersion L 𝔘 A s) (𝔘.U j)).inv
    ⟨lineSectionFrameCoordinate L 𝔘.U A s j,
      lineSectionFrameCoordinate_mem_nativeKernel L 𝔘 A s j⟩

/-- The native frame section maps to the actual section coordinate, with no chosen scalar. -/
lemma nativeZeroIdealFrameSection_inclusion (j : 𝔘.ι) :
    (immersionIdealInclusion (finiteFrameSectionZeroImmersion L 𝔘 A s)).app (𝔘.U j)
      (nativeZeroIdealFrameSection L 𝔘 A s j) =
      lineSectionFrameCoordinate L 𝔘.U A s j := by
  exact CategoryTheory.congr_fun
    (immersionIdealSectionsIso_inv_inclusion
      (finiteFrameSectionZeroImmersion L 𝔘 A s) (𝔘.U j))
    ⟨lineSectionFrameCoordinate L 𝔘.U A s j,
      lineSectionFrameCoordinate_mem_nativeKernel L 𝔘 A s j⟩

/-- These actual ideal sections have precisely the inverse line transitions. -/
lemma nativeZeroIdealFrameSection_compatible (j k : 𝔘.ι) :
    (cocycleInv (lineFrameCocycle 𝔘.U A)).transition j k •
      moduleRes (immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s))
        inf_le_left (nativeZeroIdealFrameSection L 𝔘 A s j) =
      moduleRes (immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s))
        inf_le_right (nativeZeroIdealFrameSection L 𝔘 A s k) := by
  apply immersionIdealInclusion_app_injective
    (finiteFrameSectionZeroImmersion L 𝔘 A s) (𝔘.U j ⊓ 𝔘.U k)
  rw [Scheme.Modules.Hom.app_smul, ← moduleHom_res, ← moduleHom_res,
    nativeZeroIdealFrameSection_inclusion, nativeZeroIdealFrameSection_inclusion]
  exact lineSectionFrameCoordinate_inverse_compatible L 𝔘.U A s j k

/-- The normalized inverse-line map lands in the actual native immersion ideal sheaf. -/
def inverseLineToNativeZeroIdeal :
    chartModule 𝔘.U (cocycleInv (lineFrameCocycle 𝔘.U A)) ⟶
      immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s) :=
  chartMap 𝔘.U (cocycleInv (lineFrameCocycle 𝔘.U A))
    (immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s)) 𝔘.covers
    (nativeZeroIdealFrameSection L 𝔘 A s)
    (nativeZeroIdealFrameSection_compatible L 𝔘 A s)

/-- The factorization retains the literal section-induced inclusion into O. -/
lemma inverseLineToNativeZeroIdeal_inclusion :
    inverseLineToNativeZeroIdeal L 𝔘 A s ≫
      immersionIdealInclusion (finiteFrameSectionZeroImmersion L 𝔘 A s) =
    inverseLineSectionToUnit L 𝔘.U A s 𝔘.covers :=
  chartMap_postcompose 𝔘.U (cocycleInv (lineFrameCocycle 𝔘.U A)) 𝔘.covers
    (immersionIdealInclusion (finiteFrameSectionZeroImmersion L 𝔘 A s))
    (nativeZeroIdealFrameSection L 𝔘 A s)
    (nativeZeroIdealFrameSection_compatible L 𝔘 A s)
    (lineSectionFrameCoordinate L 𝔘.U A s)
    (lineSectionFrameCoordinate_inverse_compatible L 𝔘.U A s)
    (nativeZeroIdealFrameSection_inclusion L 𝔘 A s)

end NativeZero
end ArithCoh.TwistGeneration
