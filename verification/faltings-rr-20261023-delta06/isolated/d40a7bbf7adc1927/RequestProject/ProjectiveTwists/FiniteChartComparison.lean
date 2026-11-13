module
public import RequestProject.ProjectiveTwists.FiniteChartGluing
/-! Actual module-sheaf comparison construction; independent validation recorded separately. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.Geom
variable {X : Scheme.{0}}


section FinTwo
variable {U : Fin 2 → X.Opens} (g : ChartCocycle U)
variable (v : Γ(X, U 0 ⊓ U 1)) (h01 : g.transition 0 1 = v)

/-- Forget the redundant reverse and diagonal compatibility conditions. -/
def chartToTwoApp (W : X.Opens) :
    ChartSec U g W →ₗ[Γ(X, W)] TwoChartSec (U 0) (U 1) v W where
  toFun s := ⟨(s.1 0, s.1 1), by simpa only [h01] using s.compat 0 1⟩
  map_add' s t := TwoChartSec.ext' rfl rfl
  map_smul' r s := TwoChartSec.ext' rfl rfl

@[simp] lemma chartToTwoApp_fst (W : X.Opens) (s : ChartSec U g W) :
    (chartToTwoApp g v h01 W s).1.1 = s.1 0 := rfl
@[simp] lemma chartToTwoApp_snd (W : X.Opens) (s : ChartSec U g W) :
    (chartToTwoApp g v h01 W s).1.2 = s.1 1 := rfl

/-- The backwards overlap relation follows from the forwards relation and the cocycle law. -/
lemma chartToTwoApp_bijective (W : X.Opens) :
    Function.Bijective (chartToTwoApp g v h01 W) := by
  constructor
  · intro s t h
    apply ChartSec.ext'
    exact Fin.forall_fin_two.2
      ⟨congrArg (fun a => a.1.1) h, congrArg (fun a => a.1.2) h⟩
  · intro s
    let a : ∀ i : Fin 2, Γ(X, W ⊓ U i) :=
      (piFinTwoEquiv (fun i => Γ(X, W ⊓ U i))).symm (s.1.1, s.1.2)
    have ha : ∀ i j, resO (twoChart_le₁ (U i) (U j) W) (a i) =
        resO (twoChart_le₃ (U i) (U j) W) (g.transition i j) *
          resO (twoChart_le₂ (U i) (U j) W) (a j) := by
      intro i j
      fin_cases i <;> fin_cases j
      · change resO _ s.1.1 = resO _ (g.transition 0 0) * resO _ s.1.1
        have hz : resO (twoChart_le₃ (U 0) (U 0) W) (g.transition 0 0) = 1 :=
          g.identity 0 (W ⊓ (U 0 ⊓ U 0)) (inf_le_right.trans inf_le_left)
        exact ((congrArg (fun z : Γ(X, W ⊓ (U 0 ⊓ U 0)) =>
          z * resO (twoChart_le₂ (U 0) (U 0) W) s.1.1) hz).trans (one_mul _)).symm
      · change resO _ s.1.1 = resO _ (g.transition 0 1) * resO _ s.1.2
        rw [h01]
        exact s.compat
      · change resO _ s.1.2 = resO _ (g.transition 1 0) * resO _ s.1.1
        have hc := congrArg (resO (le_inf inf_le_left
          (le_inf (inf_le_right.trans inf_le_right) (inf_le_right.trans inf_le_left)) :
            W ⊓ (U 1 ⊓ U 0) ≤ W ⊓ (U 0 ⊓ U 1))) s.compat
        simp only [map_mul, resO_resO] at hc
        have hc' : resO (twoChart_le₂ (U 1) (U 0) W) s.1.1 =
            resO (le_inf (inf_le_right.trans inf_le_right)
              (inf_le_right.trans inf_le_left) : W ⊓ (U 1 ⊓ U 0) ≤ U 0 ⊓ U 1)
              (g.transition 0 1) * resO (twoChart_le₁ (U 1) (U 0) W) s.1.2 := by
          simpa only [h01] using hc
        have hg : resO (twoChart_le₃ (U 1) (U 0) W) (g.transition 1 0) *
            resO (le_inf (inf_le_right.trans inf_le_right)
              (inf_le_right.trans inf_le_left) : W ⊓ (U 1 ⊓ U 0) ≤ U 0 ⊓ U 1)
              (g.transition 0 1) = 1 :=
          (g.composition 1 0 1 (W ⊓ (U 1 ⊓ U 0))
            (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
            (inf_le_right.trans inf_le_left)).trans
              (g.identity 1 (W ⊓ (U 1 ⊓ U 0)) (inf_le_right.trans inf_le_left))
        exact (calc
          resO (twoChart_le₃ (U 1) (U 0) W) (g.transition 1 0) *
              resO (twoChart_le₂ (U 1) (U 0) W) s.1.1 =
            resO (twoChart_le₃ (U 1) (U 0) W) (g.transition 1 0) *
              (resO (le_inf (inf_le_right.trans inf_le_right)
                (inf_le_right.trans inf_le_left) : W ⊓ (U 1 ⊓ U 0) ≤ U 0 ⊓ U 1)
                (g.transition 0 1) * resO (twoChart_le₁ (U 1) (U 0) W) s.1.2) :=
            congrArg (fun z : Γ(X, W ⊓ (U 1 ⊓ U 0)) =>
              resO (twoChart_le₃ (U 1) (U 0) W) (g.transition 1 0) * z) hc'
          _ = (resO (twoChart_le₃ (U 1) (U 0) W) (g.transition 1 0) *
              resO (le_inf (inf_le_right.trans inf_le_right)
                (inf_le_right.trans inf_le_left) : W ⊓ (U 1 ⊓ U 0) ≤ U 0 ⊓ U 1)
                (g.transition 0 1)) * resO (twoChart_le₁ (U 1) (U 0) W) s.1.2 :=
            (mul_assoc _ _ _).symm
          _ = resO (twoChart_le₁ (U 1) (U 0) W) s.1.2 :=
            (congrArg (fun z : Γ(X, W ⊓ (U 1 ⊓ U 0)) =>
              z * resO (twoChart_le₁ (U 1) (U 0) W) s.1.2) hg).trans (one_mul _)).symm
      · change resO _ s.1.2 = resO _ (g.transition 1 1) * resO _ s.1.2
        have hz : resO (twoChart_le₃ (U 1) (U 1) W) (g.transition 1 1) = 1 :=
          g.identity 1 (W ⊓ (U 1 ⊓ U 1)) (inf_le_right.trans inf_le_left)
        exact ((congrArg (fun z : Γ(X, W ⊓ (U 1 ⊓ U 1)) =>
          z * resO (twoChart_le₂ (U 1) (U 1) W) s.1.2) hz).trans (one_mul _)).symm
    exact ⟨⟨a, ha⟩, TwoChartSec.ext' rfl rfl⟩

/-- Canonical sectionwise linear equivalence, literally projection to the two chart coordinates. -/
def chartToTwoEquiv (W : X.Opens) :
    ChartSec U g W ≃ₗ[Γ(X, W)] TwoChartSec (U 0) (U 1) v W :=
  LinearEquiv.ofBijective (chartToTwoApp g v h01 W) (chartToTwoApp_bijective g v h01 W)

lemma chartToTwoEquiv_res {W W' : X.Opens} (h : W' ≤ W) (s : ChartSec U g W) :
    chartToTwoEquiv g v h01 W' (chartRes h s) =
      twoChartRes h (chartToTwoEquiv g v h01 W s) := by
  exact TwoChartSec.ext' rfl rfl

/-- Actual sheaf isomorphism between finite tuple gluing and the established two-chart sheaf. -/
def chartToTwoIso : chartModule U g ≅ twoChartModule (U 0) (U 1) v :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W => (chartToTwoEquiv g v h01 W.unop).toModuleIso)
      (by
        intro W₁ W₂ f
        ext s
        exact chartToTwoEquiv_res g v h01 f.unop.le s))

/-- The two-chart comparison preserves the first local frame exactly. -/
lemma chartToTwoEquiv_frame_zero (v : Γ(X, U 0 ⊓ U 1)ˣ)
    (h01 : g.transition 0 1 = (v : Γ(X, U 0 ⊓ U 1)))
    {W : X.Opens} (hW : W ≤ U 0) (s : ChartSec U g W) :
    twoChartSecLeft v hW (chartToTwoEquiv g v h01 W s) = chartSections g 0 hW s := rfl

/-- The two-chart comparison preserves the second local frame exactly. -/
lemma chartToTwoEquiv_frame_one (v : Γ(X, U 0 ⊓ U 1)ˣ)
    (h01 : g.transition 0 1 = (v : Γ(X, U 0 ⊓ U 1)))
    {W : X.Opens} (hW : W ≤ U 1) (s : ChartSec U g W) :
    twoChartSecRight v hW (chartToTwoEquiv g v h01 W s) = chartSections g 1 hW s := rfl

end FinTwo
end ArithCoh.Geom
