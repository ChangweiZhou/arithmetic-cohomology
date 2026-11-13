module

public import RequestProject.ProjectiveTwists.FiniteChartGluing

/-! Actual chart-module morphisms obtained from the sheaf gluing axiom.
Exact original generic bodies, isolated from projective twists. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.Geom
universe u
variable {X : Scheme.{u}}

/-- Restriction of an actual module-sheaf section. -/
abbrev moduleRes (F : X.Modules) {W W' : X.Opens} (h : W' ≤ W) :
    Γ(F, W) →+ Γ(F, W') := (F.presheaf.map (homOfLE h).op).hom

@[simp] lemma moduleRes_comp (F : X.Modules) {W W' W'' : X.Opens}
    (h : W' ≤ W) (h' : W'' ≤ W') (s : Γ(F, W)) :
    moduleRes F h' (moduleRes F h s) = moduleRes F (h'.trans h) s := by
  change F.presheaf.map (homOfLE h').op (F.presheaf.map (homOfLE h).op s) = _
  rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
  rfl

@[simp] lemma moduleRes_refl (F : X.Modules) {W : X.Opens}
    (h : W ≤ W) (s : Γ(F, W)) : moduleRes F h s = s := by
  change F.presheaf.map (𝟙 (op W)) s = s
  rw [F.presheaf.map_id]
  rfl

@[simp] lemma moduleRes_smul (F : X.Modules) {W W' : X.Opens}
    (h : W' ≤ W) (r : Γ(X, W)) (s : Γ(F, W)) :
    moduleRes F h (r • s) = resO h r • moduleRes F h s :=
  F.map_smul (homOfLE h) r s

variable {ι : Type u} (U : ι → X.Opens) (g : ChartCocycle U)
  (F : X.Modules) (hU : (⨆ i, U i) = ⊤)
  (t : ∀ i, Γ(F, U i))
  (ht : ∀ i j, g.transition i j • moduleRes F inf_le_left (t i) =
    moduleRes F inf_le_right (t j))

include hU

lemma chartMap_cover (W : X.Opens) : W ≤ ⨆ i, W ⊓ U i := by
  simp_rw [inf_comm W]
  rw [← iSup_inf_eq, hU, top_inf_eq]

include ht

/-- The local products of coordinates and coefficient sections glue uniquely
in the target's actual sheaf. -/
lemma chartMap_existsUnique (W : X.Opens) (s : ChartSec U g W) :
    ∃! z : Γ(F, W), ∀ i, moduleRes F inf_le_left z =
      s.1 i • moduleRes F inf_le_right (t i) := by
  refine (TopCat.Sheaf.existsUnique_gluing' ⟨F.presheaf, F.isSheaf⟩
    (fun i => W ⊓ U i) W (fun i => homOfLE inf_le_left)
    (chartMap_cover U hU W) (fun i => s.1 i • moduleRes F inf_le_right (t i)) ?_)
  intro i j
  let hpair : (W ⊓ U i) ⊓ (W ⊓ U j) ≤ U i ⊓ U j :=
    le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  have hc := congrArg (resO (le_inf (inf_le_left.trans inf_le_left) hpair))
    (s.compat i j)
  have hh := congrArg (moduleRes F hpair) (ht i j)
  change moduleRes F inf_le_left (s.1 i • moduleRes F inf_le_right (t i)) =
    moduleRes F inf_le_right (s.1 j • moduleRes F inf_le_right (t j))
  simp only [moduleRes_smul, moduleRes_comp] at hh ⊢
  simp only [map_mul, resO_resO] at hc
  rw [hc, mul_smul, smul_comm, hh]

/-- The glued target section. -/
def chartMapSection (W : X.Opens) (s : ChartSec U g W) : Γ(F, W) :=
  (chartMap_existsUnique U g F hU t ht W s).exists.choose

@[simp] lemma chartMapSection_restrict (W : X.Opens) (s : ChartSec U g W) (i : ι) :
    moduleRes F inf_le_left (chartMapSection U g F hU t ht W s) =
      s.1 i • moduleRes F inf_le_right (t i) :=
  (chartMap_existsUnique U g F hU t ht W s).exists.choose_spec i

lemma chartMapSection_add (W : X.Opens) (s s' : ChartSec U g W) :
    chartMapSection U g F hU t ht W (s + s') =
      chartMapSection U g F hU t ht W s + chartMapSection U g F hU t ht W s' := by
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨F.presheaf, F.isSheaf⟩
    (fun i => W ⊓ U i) W (fun i => homOfLE inf_le_left)
    (chartMap_cover U hU W) _ _ (fun i => ?_)
  change moduleRes F inf_le_left _ = moduleRes F inf_le_left _
  rw [map_add, chartMapSection_restrict, chartMapSection_restrict, chartMapSection_restrict]
  exact add_smul (s.1 i) (s'.1 i) _

lemma chartMapSection_smul (W : X.Opens) (r : Γ(X, W)) (s : ChartSec U g W) :
    chartMapSection U g F hU t ht W (r • s) =
      r • chartMapSection U g F hU t ht W s := by
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨F.presheaf, F.isSheaf⟩
    (fun i => W ⊓ U i) W (fun i => homOfLE inf_le_left)
    (chartMap_cover U hU W) _ _ (fun i => ?_)
  change moduleRes F inf_le_left _ = moduleRes F inf_le_left _
  rw [moduleRes_smul, chartMapSection_restrict, chartMapSection_restrict]
  exact mul_smul _ _ _

lemma chartMapSection_res {W W' : X.Opens} (h : W' ≤ W) (s : ChartSec U g W) :
    chartMapSection U g F hU t ht W' (chartRes h s) =
      moduleRes F h (chartMapSection U g F hU t ht W s) := by
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨F.presheaf, F.isSheaf⟩
    (fun i => W' ⊓ U i) W' (fun i => homOfLE inf_le_left)
    (chartMap_cover U hU W') _ _ (fun i => ?_)
  have hh := congrArg (moduleRes F (inf_le_inf_right (U i) h))
    (chartMapSection_restrict U g F hU t ht W s i)
  change moduleRes F inf_le_left _ = moduleRes F inf_le_left _
  simp only [moduleRes_comp, moduleRes_smul] at hh ⊢
  rw [chartMapSection_restrict, hh]
  rfl

/-- A genuine morphism of module sheaves, obtained by gluing the local products. -/
def chartMap : chartModule U g ⟶ F :=
  ⟨{ app := fun W => ModuleCat.ofHom
       { toFun := chartMapSection U g F hU t ht W.unop
         map_add' := chartMapSection_add U g F hU t ht W.unop
         map_smul' := chartMapSection_smul U g F hU t ht W.unop }
     naturality := fun {W W'} f => by
       ext s
       exact chartMapSection_res U g F hU t ht f.unop.le s }⟩

/-- On any subopen of a chart, the glued map is coordinate multiplication. -/
lemma chartMap_app_on_chart (i : ι) {W : X.Opens} (hi : W ≤ U i)
    (s : ChartSec U g W) :
    (chartMap U g F hU t ht).app W s =
      chartSections g i hi s • moduleRes F hi (t i) := by
  have hh := congrArg (moduleRes F (le_inf le_rfl hi))
    (chartMapSection_restrict U g F hU t ht W s i)
  simpa only [moduleRes_comp, moduleRes_refl, moduleRes_smul, chartSections_apply] using hh

/-- The actual chart frame is sent to its prescribed coefficient section. -/
@[simp] lemma chartMap_app_frame (i : ι) :
    (chartMap U g F hU t ht).app (U i) ((chartSections g i le_rfl).symm 1) = t i := by
  rw [chartMap_app_on_chart U g F hU t ht i le_rfl,
    LinearEquiv.apply_symm_apply, one_smul, moduleRes_refl]

end ArithCoh.Geom
