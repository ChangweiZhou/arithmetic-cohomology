module

public import RequestProject.RelativeCanonical.LineRepresentation
public import RequestProject.RelativeCanonical.TensorLocalFrames

/-!
# Pullback of chart line bundles

A chart line bundle `chartModule U g` on `X` is glued from copies of `𝒪` on a cover `U` along a
cocycle `g`. For an arbitrary morphism `f : Y ⟶ X` we identify its pullback with the chart line
bundle of the pulled-back cocycle on the pulled-back cover:

`f^* chartModule U g ≅ chartModule (f⁻¹ U) (f^♯ g)`  (`pullbackChartIso`).

* `chartUnitFrame g i`: the chart section with `i`-th coordinate `1`, the frame on `U i`.
  `chartUnitFrame_compat`: `g_ij • e_i = e_j` on `U i ⊓ U j`.
* `chartModule_hom_ext`: two maps out of a chart module agreeing on the frames are equal.
* `pullbackCocycle f g`: the cocycle `f^♯ g_ij` on `f⁻¹ U`.
* Both directions of the isomorphism are built with the existing gluing map `chartMap`:
  - `pullbackChartInv` sends frames to the unit images `η(e_i)` of the frames;
  - `pullbackChartHom` is adjoint to the map `chartModule U g ⟶ f_* chartModule (f⁻¹ U) (f^♯ g)`
    sending frames to frames.
  Both composites are identities because they fix the frames.

The isomorphism is canonical. No local frame of the pullback is chosen, and no hypothesis on `f` is
needed.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

/-- Morphisms of modules commute with restriction. -/
lemma app_moduleRes {X : Scheme.{0}} {M F : X.Modules} (χ : M ⟶ F) {W W' : X.Opens} (h : W' ≤ W)
    (s : Γ(M, W)) : χ.app W' (moduleRes M h s) = moduleRes F h (χ.app W s) :=
  ConcreteCategory.congr_hom (χ.mapPresheaf.naturality (homOfLE h).op) s

section Frames

variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens} (g : ChartCocycle U)

/-- The chart frame on `U i`. -/
def chartUnitFrame (i : ι) : Γ(chartModule U g, U i) := (chartSections g i le_rfl).symm 1

lemma chartSections_chartUnitFrame (i : ι) {W : X.Opens} (hW : W ≤ U i) :
    chartSections g i hW (chartRes hW (chartUnitFrame g i)) = 1 := by
  rw [chartSections_res g i le_rfl hW, chartUnitFrame, LinearEquiv.apply_symm_apply, map_one]

lemma chartUnitFrame_compat (i j : ι) :
    g.transition i j • moduleRes (chartModule U g) inf_le_left (chartUnitFrame g i) =
      moduleRes (chartModule U g) inf_le_right (chartUnitFrame g j) := by
  apply (chartSections g i (inf_le_left : U i ⊓ U j ≤ U i)).injective
  change chartSections g i inf_le_left (g.transition i j • chartRes inf_le_left (chartUnitFrame g i)) =
    chartSections g i inf_le_left (chartRes inf_le_right (chartUnitFrame g j))
  rw [map_smul, chartSections_chartUnitFrame, smul_eq_mul, mul_one,
    chartSections_transition g i j (le_refl (U i ⊓ U j)), resO_refl]
  change _ = _ * chartSections g j (inf_le_right) (chartRes inf_le_right (chartUnitFrame g j))
  rw [chartSections_chartUnitFrame, mul_one]

/-- A chart section on a subopen of `U i` is its coordinate times the restricted frame. -/
lemma eq_smul_chartUnitFrame (i : ι) {W : X.Opens} (hW : W ≤ U i) (s : ChartSec U g W) :
    s = chartSections g i hW s • chartRes hW (chartUnitFrame g i) := by
  apply (chartSections g i hW).injective
  rw [map_smul, chartSections_chartUnitFrame, smul_eq_mul, mul_one]

/-- Two maps out of a chart module agreeing on the frames are equal. -/
lemma chartModule_hom_ext (hU : (⨆ i, U i) = ⊤) {F : X.Modules} {φ ψ : chartModule U g ⟶ F}
    (h : ∀ i, φ.app (U i) (chartUnitFrame g i) = ψ.app (U i) (chartUnitFrame g i)) : φ = ψ := by
  ext W s
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨F.presheaf, F.isSheaf⟩
    (fun i => W ⊓ U i) W (fun i => homOfLE inf_le_left)
    (chartMap_cover U hU W) _ _ (fun i => ?_)
  have key : ∀ χ : chartModule U g ⟶ F, moduleRes F (inf_le_left : W ⊓ U i ≤ W) (χ.app W s) =
      chartSections g i inf_le_right (chartRes inf_le_left s) •
        moduleRes F (inf_le_right : W ⊓ U i ≤ U i) (χ.app (U i) (chartUnitFrame g i)) := by
    intro χ
    rw [← app_moduleRes, ← app_moduleRes, ← Scheme.Modules.Hom.app_smul]
    congr 1
    exact eq_smul_chartUnitFrame g i inf_le_right (chartRes inf_le_left s)
  change moduleRes F inf_le_left (φ.app W s) = moduleRes F inf_le_left (ψ.app W s)
  rw [key φ, key ψ, h i]

/-- The glued map sends the chart frame to the prescribed section. -/
@[simp] lemma chartMap_app_chartUnitFrame (hU : (⨆ i, U i) = ⊤) (F : X.Modules)
    (t : ∀ i, Γ(F, U i))
    (ht : ∀ i j, g.transition i j • moduleRes F inf_le_left (t i) = moduleRes F inf_le_right (t j))
    (i : ι) : (chartMap U g F hU t ht).app (U i) (chartUnitFrame g i) = t i :=
  chartMap_app_frame U g F hU t ht i

end Frames


section Pullback

variable {X Y : Scheme.{0}} (f : Y ⟶ X) {ι : Type} {U : ι → X.Opens} (g : ChartCocycle U)

set_option quotPrecheck false in
local notation "η" f => (Scheme.Modules.pullbackPushforwardAdjunction f).unit

/-- `f^♯` commutes with restriction. -/
lemma app_resO {W W' : X.Opens} (h : W' ≤ W) (a : Γ(X, W)) :
    f.app W' (resO h a) = resO (f.preimage_mono h) (f.app W a) := by
  have := ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) a
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at this
  exact this

/-- **The pulled-back cocycle** `f^♯ g` on the cover `f⁻¹ U`. -/
def pullbackCocycle : ChartCocycle (fun i => f ⁻¹ᵁ U i) where
  transition i j := f.app (U i ⊓ U j) (g.transition i j)
  identity i W h := by
    have h1 := congrArg (f.app (U i)) (g.identity i (U i) le_rfl)
    rw [app_resO, map_one] at h1
    have h2 := congrArg (resO (show W ≤ f ⁻¹ᵁ U i from h)) h1
    rw [resO_resO, map_one] at h2
    exact h2
  composition i j k W hi hj hk := by
    have hW : W ≤ f ⁻¹ᵁ (U i ⊓ U j ⊓ U k) := le_inf (le_inf hi hj) hk
    have h := congrArg (fun a => resO hW (f.app _ a)) (g.composition i j k (U i ⊓ U j ⊓ U k)
      (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right)
    simp only [map_mul, app_resO, resO_resO] at h
    exact h

@[simp] lemma pullbackCocycle_transition (i j : ι) :
    (pullbackCocycle f g).transition i j = f.app (U i ⊓ U j) (g.transition i j) := rfl

/-- The pullback of a product cocycle is the product of the pullbacks. -/
lemma pullbackCocycle_product_transition (h : ChartCocycle U) (i j : ι) :
    (pullbackCocycle f (productChartCocycle g h)).transition i j =
      (pullbackCocycle f g).transition i j * (pullbackCocycle f h).transition i j :=
  map_mul _ _ _

lemma preimage_iSup_eq_top (hU : (⨆ i, U i) = ⊤) : (⨆ i, f ⁻¹ᵁ U i) = ⊤ := by
  rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top]

/-- The unit image of the chart frame: a section of `f^* chartModule U g` over `f⁻¹ U i`. -/
def pullbackFrameSection (i : ι) :
    Γ((Scheme.Modules.pullback f).obj (chartModule U g), f ⁻¹ᵁ U i) :=
  ((η f).app (chartModule U g)).app (U i) (chartUnitFrame g i)

lemma pullbackFrameSection_compat (i j : ι) :
    (pullbackCocycle f g).transition i j •
        moduleRes ((Scheme.Modules.pullback f).obj (chartModule U g)) inf_le_left
          (pullbackFrameSection f g i) =
      moduleRes ((Scheme.Modules.pullback f).obj (chartModule U g)) inf_le_right
        (pullbackFrameSection f g j) := by
  have h := congrArg (((η f).app (chartModule U g)).app (U i ⊓ U j)) (chartUnitFrame_compat g i j)
  have h1 := app_moduleRes ((η f).app (chartModule U g)) (inf_le_left : U i ⊓ U j ≤ U i)
    (chartUnitFrame g i)
  have h2 := app_moduleRes ((η f).app (chartModule U g)) (inf_le_right : U i ⊓ U j ≤ U j)
    (chartUnitFrame g j)
  rw [Scheme.Modules.Hom.app_smul] at h
  exact Eq.trans (congrArg (g.transition i j • ·) h1).symm (h.trans h2)

variable (hU : (⨆ i, U i) = ⊤)

/-- `chartModule (f⁻¹ U) (f^♯ g) ⟶ f^* chartModule U g`, sending frames to the unit images of
frames. -/
def pullbackChartInv : chartModule (fun i => f ⁻¹ᵁ U i) (pullbackCocycle f g) ⟶
    (Scheme.Modules.pullback f).obj (chartModule U g) :=
  chartMap _ (pullbackCocycle f g) _ (preimage_iSup_eq_top f hU) (pullbackFrameSection f g)
    (pullbackFrameSection_compat f g)

/-- The frames of the pulled-back chart module, as sections of its pushforward. -/
lemma pushforwardFrame_compat (i j : ι) :
    g.transition i j •
        moduleRes ((Scheme.Modules.pushforward f).obj
          (chartModule (fun i => f ⁻¹ᵁ U i) (pullbackCocycle f g))) inf_le_left
          (chartUnitFrame (pullbackCocycle f g) i) =
      moduleRes ((Scheme.Modules.pushforward f).obj
          (chartModule (fun i => f ⁻¹ᵁ U i) (pullbackCocycle f g))) inf_le_right
        (chartUnitFrame (pullbackCocycle f g) j) :=
  chartUnitFrame_compat (pullbackCocycle f g) i j

/-- `chartModule U g ⟶ f_* chartModule (f⁻¹ U) (f^♯ g)`, sending frames to frames. -/
def pullbackChartAdj : chartModule U g ⟶
    (Scheme.Modules.pushforward f).obj (chartModule (fun i => f ⁻¹ᵁ U i) (pullbackCocycle f g)) :=
  chartMap U g _ hU (fun i => chartUnitFrame (pullbackCocycle f g) i) (pushforwardFrame_compat f g)

/-- The adjoint map `f^* chartModule U g ⟶ chartModule (f⁻¹ U) (f^♯ g)`. -/
def pullbackChartHom : (Scheme.Modules.pullback f).obj (chartModule U g) ⟶
    chartModule (fun i => f ⁻¹ᵁ U i) (pullbackCocycle f g) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm (pullbackChartAdj f g hU)

lemma unit_comp_pullbackChartHom :
    (η f).app (chartModule U g) ≫ (Scheme.Modules.pushforward f).map (pullbackChartHom f g hU) =
      pullbackChartAdj f g hU := by
  have h := Adjunction.homEquiv_unit (Scheme.Modules.pullbackPushforwardAdjunction f) _ _
    (pullbackChartHom f g hU)
  rw [← h]
  exact Equiv.apply_symm_apply _ _

/-- **Pullback of chart line bundles.** `f^* chartModule U g ≅ chartModule (f⁻¹ U) (f^♯ g)`. -/
def pullbackChartIso : (Scheme.Modules.pullback f).obj (chartModule U g) ≅
    chartModule (fun i => f ⁻¹ᵁ U i) (pullbackCocycle f g) where
  hom := pullbackChartHom f g hU
  inv := pullbackChartInv f g hU
  hom_inv_id := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_id]
    change ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
        (pullbackChartAdj f g hU)) ≫ _ = _
    rw [Equiv.apply_symm_apply]
    refine chartModule_hom_ext g hU (fun i => ?_)
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    change (pullbackChartInv f g hU).app (f ⁻¹ᵁ U i)
      ((pullbackChartAdj f g hU).app (U i) (chartUnitFrame g i)) = _
    rw [pullbackChartAdj, chartMap_app_chartUnitFrame]
    exact chartMap_app_chartUnitFrame _ _ _ _ _ i
  inv_hom_id := by
    refine chartModule_hom_ext (pullbackCocycle f g) (preimage_iSup_eq_top f hU) (fun i => ?_)
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, pullbackChartInv,
      chartMap_app_chartUnitFrame]
    have h := ConcreteCategory.congr_hom
      (congrArg (fun φ => Scheme.Modules.Hom.app φ (U i)) (unit_comp_pullbackChartHom f g hU))
      (chartUnitFrame g i)
    beta_reduce at h
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
    change (pullbackChartHom f g hU).app (f ⁻¹ᵁ U i) (pullbackFrameSection f g i) =
      (pullbackChartAdj f g hU).app (U i) (chartUnitFrame g i) at h
    rw [h, pullbackChartAdj, chartMap_app_chartUnitFrame]
    rfl

end Pullback

end ArithCoh.DRR.Divisor
