module

public import RequestProject.Jorgenson.Degeneration.TowerFayMember
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AnalyticBasis
public import RequestProject.Jorgenson.Degeneration.FayBaseTateInputs

/-!
# The base of the Fay tower: the marked flat torus with `d` reserved pairs

* `torusSeedFay b hb : SeedFay (torusBaseAtlas b hb) (torusBase b hb) markedFirst markedSecond
  (Ωt b)`: the **constructed** Fay seed data of the marked flat torus on its six-chart atlas
  (`torusSeeds`, `torusSeedsFirstKindBasis`, `torusBPeriods` at `r = 1/2`, period matrix `(ib)`).
* The bottom level `torusLevel d` uses the extended atlas `torusAtlasR (towerB d) _ d` (six
  charts and `2d` reserved charts) and the spin atlas `torusSpinR … true true`. The residual
  `TorusBaseResidual d` asks for: a marking of `torusAtlasR` with period matrix `Ωt (towerB d)`
  and spin characteristic `0` (the torus marking pushed along the sub-atlas `Sum.inl`, cf.
  `PairOne.subPushMarking` / `sub_periodMatrix`, and the spin computation of
  `PairZeroTorusSpin` redone for `torusSpinR`), seed data on `torusAtlasR` for the old marked
  pair (sub-atlas transfer of `torusSeedFay`) and for each reserved pair (transport of
  `torusSeedFay` by the translation `W ↦ W + i (h_k - 3b/4)`, which maps the old marked pair to
  the `k`-th reserved pair).
* `torusLevelFay h : TowerFay (torusLevel d)` from `h : TorusBaseResidual d`.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairTower

open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate
open ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.Degeneration.Fay

/-- **The constructed Fay seed data of the marked flat torus** (six-chart atlas, `r = 1/2`). -/
def torusSeedFay (b : ℝ) (hb : 0 < b) :
    SeedFay (ι := Unit) (torusBaseAtlas b hb) (torusBase b hb) markedFirst markedSecond (Ωt b) where
  N := torusSeeds b hb
  F := PairZero.torusSeedsFirstKindBasis b hb
  r := 1 / 2
  hr := by norm_num
  hr1 := by norm_num
  P := torusBPeriods b hb (1 / 2) (by norm_num) (by norm_num)
  hΩ := oldPeriodMatrix_eq b hb _ _ _

/-- **Residual (base of the tower).** On the extended torus atlas of `torusLevel d`: a marking
with period matrix `Ωt (towerB d)` and spin characteristic `0` for `torusSpinR … true true`, seed
data for the old marked pair and for every reserved pair, all with period matrix
`Ωt (towerB d)`. -/
def TorusBaseResidual (d : ℕ) : Prop :=
  ∃ mB : ArithCoh.Theta.SymplecticMarking (torusLevel d).S (torusLevel d).ι,
    ArithCoh.Theta.IsSpinCharacteristic (torusLevel d).S mB (spinCocycle (torusLevel d).Q)
        (spinData_spinCocycle (torusLevel d).Q) (0 : ArithCoh.Theta.HalfChar (torusLevel d).ι) ∧
      ArithCoh.Theta.periodMatrix (torusLevel d).S mB = Ωt (towerB d) ∧
      Nonempty (SeedFay (torusLevel d).S (torusLevel d).B (torusLevel d).e₁ (torusLevel d).e₂
        (Ωt (towerB d))) ∧
      ∀ k, Nonempty (SeedFay (torusLevel d).S ((torusLevel d).res k).R ((torusLevel d).res k).r₁
        ((torusLevel d).res k).r₂ (Ωt (towerB d)))

/-- Changing the prescribed period matrix of seed data along an equality. -/
def SeedFay.castΩ {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {ι : Type} [Fintype ι] [DecidableEq ι] {S : FiniteHolAtlas X} {R : BaseCharts X}
    {r₁ r₂ : S.ι} {Ω Ω' : Matrix ι ι ℂ} (h : Ω = Ω') (D : SeedFay S R r₁ r₂ Ω) :
    SeedFay S R r₁ r₂ Ω' where
  N := D.N
  F := D.F
  r := D.r
  hr := D.hr
  hr1 := D.hr1
  P := D.P
  hΩ := D.hΩ.trans h

/-- **The Fay data of the bottom level** from the base residual. -/
def torusLevelFay {d : ℕ} (h : TorusBaseResidual d) : TowerFay (torusLevel d) where
  mB := h.choose
  hε := h.choose_spec.1
  base := (Classical.choice h.choose_spec.2.2.1).castΩ h.choose_spec.2.1.symm
  res k := (Classical.choice (h.choose_spec.2.2.2 k)).castΩ h.choose_spec.2.1.symm


end ArithCoh.Jorgenson.Degeneration.PairTower
