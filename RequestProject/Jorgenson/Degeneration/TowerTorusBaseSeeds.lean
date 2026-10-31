module

public import RequestProject.Jorgenson.Degeneration.TowerTorusBaseBasis
public import RequestProject.Jorgenson.Degeneration.TowerFayMember
public import RequestProject.Jorgenson.Degeneration.PairOneGenusTwoSpin
public import RequestProject.Jorgenson.Degeneration.PairZeroTorusSpin
public import RequestProject.Jorgenson.Degeneration.PairZeroTorusMarking

/-!
# Fay seed data and the marking of the bottom level of the tower

* `seedFayQ M : SeedFay (torusAtlasR b hb d) M.B M.e₁ M.e₂ (Ωt b)`: the constructed Fay seed data
  of any marked pair of the extended torus atlas (`torusSeedsQ`, `torusSeedsFirstKindBasisQ`,
  `torusBPeriodsQ` at `r = 1/2`, period matrix `(ib)`);
* `oldSpec b hb d`: the old marked pair `torusBase b hb` (height `3b/4`) as a marked pair of
  `torusAtlasR b hb d`; `resSpec b hb hbd k`: the `k`-th reserved pair (height `h_k`);
* `towerTorusMarking`: the torus marking pushed to the extended atlas, with period matrix `(ib)`
  (`towerTorusMarking_periodMatrix`) and spin characteristic `0` for `torusSpinR … true true`
  (`towerTorusMarking_spin`);
* **`towerTorusSeeds d`**: seed data on the bottom level `torusLevel d` for the old marked pair and
  for every reserved pair, all with period matrix `Ωt (towerB d)`;
* **`towerTorusBaseResidual d`**: the full base residual (marking, spin, period matrix, seeds).
-/

@[expose] public noncomputable section

open Set Topology Filter Complex
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.PairTower
open ArithCoh.Jorgenson.ThetaBridge

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerTorusBase

/-! ### Seed data of a marked pair -/

section Seeds

variable {b : ℝ} {hb : 0 < b} {d : ℕ}

/-- **The constructed Fay seed data of a marked pair of the extended torus atlas.** -/
def seedFayQ (M : PairSpec b hb d) :
    letI := torusChartedSpace b hb
    SeedFay (ι := Unit) (torusAtlasR b hb d) M.B M.e₁ M.e₂ (Ωt b) :=
  letI := torusChartedSpace b hb
  { N := torusSeedsQ M
    F := torusSeedsFirstKindBasisQ M
    r := 1 / 2
    hr := by norm_num
    hr1 := by norm_num
    P := torusBPeriodsQ M (1 / 2) (by norm_num) (by norm_num)
    hΩ := oldPeriodMatrixQ_eq M _ _ _ }

end Seeds

/-! ### The old and the reserved marked pairs -/

variable (b : ℝ) (hb : 0 < b) (d : ℕ)

/-- **The old marked pair** (height `3b/4`, flat charts `(·, true)`). -/
def oldSpec : PairSpec b hb d where
  h := 3 * b / 4
  c := true
  e₁ := .inl markedFirst
  e₂ := .inl markedSecond
  B := torusBase b hb
  first_eq := rfl
  second_eq := rfl
  shift₁ := by simp [shiftR, chartShift, pt₁, mp₁]
  shift₂ := by simp [shiftR, chartShift, pt₂, mp₂]
  scale₁ := rfl
  scale₂ := rfl
  lo := by have := eps_le_b b; linarith
  hi := by have := eps_le_b b; linarith
  clo := by have := eps_le_b b; simp only [offset]; linarith
  chi := by have := eps_le_b b; simp only [offset]; linarith

variable {d}

/-- **The `k`-th reserved pair** (height `h_k`, flat charts `(·, false)`). -/
def resSpec (hbd : (d : ℝ) + 2 ≤ b) (k : Fin d) : PairSpec b hb d where
  h := rht b d k
  c := false
  e₁ := .inr (k, false)
  e₂ := .inr (k, true)
  B := torusReservedBaseR b hb hbd k
  first_eq := rfl
  second_eq := rfl
  shift₁ := by simp [shiftR, rpt, mp₁]
  shift₂ := by simp [shiftR, rpt, mp₂]
  scale₁ := rfl
  scale₂ := rfl
  lo := by have := eps_le_b b; have := rht_lower b k; linarith
  hi := by
    have := eps_le_b b; have := rht_upper b hbd k; have := eps_pos b hb; linarith
  clo := by have := eps_le_b b; have := rht_lower b k; simp only [offset]; linarith
  chi := by
    have := eps_le_b b; have := rht_upper b hbd k; have := eps_le_one b
    simp only [offset]; linarith

/-! ### The seeds of the bottom level -/

/-- **Seed data of the bottom level**: for the old marked pair and for every reserved pair, all
with period matrix `Ωt (towerB d)`. -/
theorem towerTorusSeeds (d : ℕ) :
    Nonempty (SeedFay (torusLevel d).S (torusLevel d).B (torusLevel d).e₁ (torusLevel d).e₂
      (Ωt (towerB d))) ∧
    ∀ k, Nonempty (SeedFay (torusLevel d).S ((torusLevel d).res k).R ((torusLevel d).res k).r₁
      ((torusLevel d).res k).r₂ (Ωt (towerB d))) :=
  ⟨⟨seedFayQ (oldSpec (towerB d) (towerB_pos d) d)⟩,
    fun k => ⟨seedFayQ (resSpec (towerB d) (towerB_pos d) (towerB_le d) k)⟩⟩

/-! ### The marking of the extended torus atlas -/

variable (d)

/-- A chart of `torusBaseAtlas` containing a given chart of `torusAtlasR`. -/
def retQ : IdxR d → Idx
  | .inl i => i
  | .inr (_, s) => .inl (s, false)

theorem retQ_source (k : IdxR d) :
    ((torusAtlasR b hb d).chart k).source ⊆ ((torusBaseAtlas b hb).chart (retQ d k)).source := by
  rcases k with i | ⟨k, s⟩
  · exact le_rfl
  · exact source_subset_flatR b hb d (.inr (k, s))

theorem torusAtlasR_subQ :
    ∀ i, (torusBaseAtlas b hb).chart i = (torusAtlasR b hb d).chart (Sum.inl i) := fun _ => rfl

/-- **The marking of `torusAtlasR`**: the torus A/B loops pushed to the extended atlas. -/
def towerTorusMarking : ArithCoh.Theta.SymplecticMarking (torusAtlasR b hb d) Unit :=
  PairOne.subPushMarking (torusAtlasR_subQ b hb d) (retQ_source b hb d) Sum.inl_injective
    (PairZero.torusMarking b hb (PairZero.torusAreaIdentity b hb))

/-- Its period matrix is `(ib)`. -/
theorem towerTorusMarking_periodMatrix :
    ArithCoh.Theta.periodMatrix _ (towerTorusMarking b hb d) = Ωt b :=
  (PairOne.sub_periodMatrix (torusAtlasR_subQ b hb d) (retQ_source b hb d) Sum.inl_injective
    _).trans (PairZero.torusMarking_periodMatrix b hb _)

/-- **Its spin characteristic for `torusSpinR … true true` is `0`** (`sub_spinQuadratic`: the
transition functions of `torusSpinR` on the old charts are those of `torusMarkedSpin`). -/
theorem towerTorusMarking_spin :
    ArithCoh.Theta.IsSpinCharacteristic (torusAtlasR b hb d) (towerTorusMarking b hb d)
      (spinCocycle (torusSpinR b hb d true true))
      (spinData_spinCocycle (torusSpinR b hb d true true))
      (0 : ArithCoh.Theta.HalfChar Unit) := by
  have hQ := PairOne.sub_spinQuadratic (torusAtlasR_subQ b hb d) (torusSpinR b hb d true true)
    (PairZero.torusMarkedSpin b hb true true) (fun _ _ _ _ => rfl)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact (PairZero.torusALoop_spinQuadratic b hb).symm.trans (hQ _).symm
  · exact (PairZero.torusBLoop_spinQuadratic b hb).symm.trans (hQ _).symm

/-- **The full base residual of the tower** (unfolded form of `TorusBaseResidual d`): a marking of
the bottom level with spin characteristic `0` and period matrix `Ωt (towerB d)`, and seed data for
the old marked pair and for every reserved pair. -/
theorem towerTorusBaseResidual (d : ℕ) :
    ∃ mB : ArithCoh.Theta.SymplecticMarking (torusLevel d).S (torusLevel d).ι,
      ArithCoh.Theta.IsSpinCharacteristic (torusLevel d).S mB (spinCocycle (torusLevel d).Q)
          (spinData_spinCocycle (torusLevel d).Q) (0 : ArithCoh.Theta.HalfChar (torusLevel d).ι) ∧
        ArithCoh.Theta.periodMatrix (torusLevel d).S mB = Ωt (towerB d) ∧
        Nonempty (SeedFay (torusLevel d).S (torusLevel d).B (torusLevel d).e₁ (torusLevel d).e₂
          (Ωt (towerB d))) ∧
        ∀ k, Nonempty (SeedFay (torusLevel d).S ((torusLevel d).res k).R
          ((torusLevel d).res k).r₁ ((torusLevel d).res k).r₂ (Ωt (towerB d))) :=
  ⟨towerTorusMarking (towerB d) (towerB_pos d) d, towerTorusMarking_spin (towerB d) (towerB_pos d) d,
    towerTorusMarking_periodMatrix (towerB d) (towerB_pos d) d, (towerTorusSeeds d).1,
    (towerTorusSeeds d).2⟩

end ArithCoh.Jorgenson.Degeneration.TowerTorusBase
