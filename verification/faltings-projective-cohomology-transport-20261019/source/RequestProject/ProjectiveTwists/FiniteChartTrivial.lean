module
public import RequestProject.ProjectiveTwists.FiniteChartGluing
/-! Actual module-sheaf comparison construction; independent validation recorded separately. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.Geom
universe u
variable {X : Scheme.{u}}
variable {ι : Type u} (U : ι → X.Opens) (g : ChartCocycle U)


/-- The constant identity cocycle. -/
def chartCocycleOne : ChartCocycle U where
  transition _ _ := 1
  identity _ _ _ := map_one _
  composition _ _ _ _ _ _ _ := by simp

variable (h1 : ∀ i j, g.transition i j = 1)
/-- Actual restriction of a structure-sheaf section to each chart. -/
def chartOfFun (W : X.Opens) : Γ(X, W) →ₗ[Γ(X, W)] ChartSec U g W where
  toFun c := ⟨fun i => resO inf_le_left c, by
    intro i j
    show resO _ (resO _ c) = resO _ (g.transition i j) * resO _ (resO _ c)
    simp only [h1, map_one, one_mul, resO_resO]⟩
  map_add' c d := ChartSec.ext' (fun i => map_add _ _ _)
  map_smul' r c := ChartSec.ext' (fun i => map_mul _ _ _)

@[simp] lemma chartOfFun_apply (W : X.Opens) (c : Γ(X, W)) (i : ι) :
    (chartOfFun U g h1 W c).1 i = resO inf_le_left c := rfl

lemma chartOfFun_bijective (hU : (⨆ i, U i) = ⊤) (W : X.Opens) :
    Function.Bijective (chartOfFun U g h1 W) := by
  have hcov : W ≤ ⨆ i, W ⊓ U i := by
    simp_rw [inf_comm W]
    rw [← iSup_inf_eq, hU, top_inf_eq]
  constructor
  · intro c d h
    exact X.sheaf.eq_of_locally_eq' (fun i => W ⊓ U i) W
      (fun i => homOfLE inf_le_left) hcov c d
      (fun i => congrArg (fun s => s.1 i) h)
  · intro s
    obtain ⟨c, hc, _⟩ := X.sheaf.existsUnique_gluing' (fun i => W ⊓ U i) W
      (fun i => homOfLE inf_le_left) hcov (fun i => s.1 i) (by
        intro i j
        have hh := congrArg (resO (le_inf (inf_le_left.trans inf_le_left)
          (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)) :
            (W ⊓ U i) ⊓ (W ⊓ U j) ≤ W ⊓ (U i ⊓ U j))) (s.compat i j)
        simpa only [h1, map_one, one_mul, resO_resO] using hh)
    exact ⟨c, ChartSec.ext' hc⟩

/-- If the charts cover and all transitions equal one, the constructed sheaf IS `𝒪_X`.
The inverse map is uniquely obtained by actual structure-sheaf gluing. -/
def chartOneIso (hU : (⨆ i, U i) = ⊤) :
    chartModule U g ≅ SheafOfModules.unit X.ringCatSheaf :=
  ((SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W =>
      (LinearEquiv.ofBijective (chartOfFun U g h1 W.unop)
        (chartOfFun_bijective U g h1 hU W.unop)).toModuleIso)
      (by
        intro W₁ W₂ f
        refine ModuleCat.hom_ext (LinearMap.ext fun c => ChartSec.ext' (fun i => ?_))
        change resO _ (resO _ c) = resO _ (resO _ c)
        simp only [resO_resO]))).symm


end ArithCoh.Geom
