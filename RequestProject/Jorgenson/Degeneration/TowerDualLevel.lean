module

public import RequestProject.Jorgenson.Degeneration.TowerDualAssembly
public import RequestProject.Jorgenson.Degeneration.TowerFay3Data
public import RequestProject.Jorgenson.Degeneration.TowerFay2Analytic
public import RequestProject.Theta.Surface.ChordIntersection

/-!
# Route D endgame at a tower level: (α′), (β′), (γ′) from (S1) and the dual basis

`docs/Jorgenson/TOWER_INTERSECTION_DESIGN.md`, §4 (lemma N13), at the tower levels.

## Proved here

* **`codexLoops L T m bNew`**: Codex's `2(g+1)` fibre loops (pushed old loops of `T.oldB`, the
  core, a new B-loop `bNew`), *independent of any `FibreMarkingInput`*;
  **`chainIntegral_codexLoops`**: with crossing periods they have the functionals `levelPer`;
  `markingLoops_eq_codexLoops`: for an input built on `T.oldB` and `bNew`, these are the marking
  loops of `I.marking`.
* **`jform_pd`**: the Poincaré-dual identity `∫ J_Γ ∧ β = 2π ∫_δ β` for a chord loop `Γ` with the
  holomorphic periods of a loop `δ` (Hodge input; theta's `formWedge_Jform`).
* `OldDual`, `NeckDual`, `ChordDual`: the three families of §4.2 as data;
  **`FibreDualData.ofParts`**: their assembly into `FibreDualData` (with `J = Jform Γ`).
* **`levelAnalytic_of_dualData`**: (S1) on the fibre relative to `codexLoops` + `FibreDualData`
  ⟹ `LevelPeriodSymm ∧ LevelAreaBasis ∧ LevelLatticePeriods` at that `m`.
* **`LevelAnalytic3`** (the analytic residual restated with `LevelLatticePeriods`, which is what
  the fibre input consumes: `stepInput3`, `eventualFibreMarkings3`) and
  **`levelAnalytic3_of`**: `NeckClosing → ClosurePeriods → StepExactLoops → FibreDualResidual →
  LevelAnalytic3`.

## Residuals isolated here

* `StepExactLoops`: (S1) on the fibre relative to `codexLoops` (the gluing lemma, I-free form;
  `stepExact_of_stepExactLoops` shows it implies `TowerFay3.StepExact`). Note: `StepExact` as
  stated quantifies over a `FibreMarkingInput`, which needs (α′)–(γ′) — so it cannot be fed to
  the endgame directly (circular); the I-free form is required.
* `FibreDualResidual`: eventually, for each closure `bNew` and each smooth partition, the three
  families exist (`OldDual`: transfer N5 of L's dual forms; `NeckDual`: N4/N9; `ChordDual`:
  the near chord realization N10/N11 of `bNew` with `Jform` periods `0` on the old loops — the
  place where `arcB_cut` / radial avoidance enter).
-/

@[expose] public noncomputable section

open Set Topology Filter Complex

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerDual

open ArithCoh.Theta ArithCoh.Jorgenson.Surface
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking
  ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.MarkingLift
  ArithCoh.Jorgenson.Degeneration.TowerFay2 ArithCoh.Jorgenson.Degeneration.TowerFay2Analytic
  ArithCoh.Jorgenson.Degeneration.TowerFay3
  ArithCoh.Jorgenson.Degeneration.TowerIntersectionSpike

/-! ### The Poincaré-dual identity of a chord form -/

section Chord

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
  [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]

/-- **Poincaré duality of `J_Γ`**: if the chord loop `Γ` has the holomorphic periods of the chart
loop `δ`, then `∫ J_Γ ∧ β = 2π ∫_δ β` for every closed `C^∞` real form `β` (Hodge input). -/
theorem jform_pd (hH : HodgeDecompositionExistsSmooth S) (P : SmoothChartPartition S)
    (Γ : ChordLoop S) (δ : ChartLoop S) (hΓ : Γ.chordPeriodL = chainIntegral S δ)
    (β : SmoothRealForm S) (hβ : β.IsClosedForm) :
    formWedge S P.toChartPartition Γ.Jform β = 2 * Real.pi * β.chainPeriod δ.chain := by
  obtain ⟨f, φ, hφd⟩ := hH β hβ
  have hper : β.chainPeriod δ.chain = (chainIntegral S δ f).re :=
    sub_eq_zero.1 (sum_period_sub_re_chainIntegral_eq_zero β.coeff
      (fun i => (β.smooth i).continuousOn) f φ hφd δ)
  have hφs : ChartSmooth S φ := fun i => by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen (S.chart i).open_target]
    refine ⟨fun z hz => (hφd i z hz).differentiableAt.differentiableWithinAt, ?_⟩
    refine (((β.smooth i).sub (reMulCLM.contDiff.comp_contDiffOn
      (((f.2.1 i).analyticOnNhd (S.chart i).open_target).restrictScalars (𝕜 := ℝ)
        |>.contDiffOn_of_completeSpace)))).congr fun z hz => (hφd i z hz).fderiv
  have hb : ∀ i, ∀ z ∈ (S.chart i).target, β.coeff i z =
      (realPartForm f).toSmooth.coeff i z + fderiv ℝ (φ ∘ (S.chart i).symm) z := fun i z hz => by
    rw [(hφd i z hz).fderiv]
    change _ = reMulCLM (f.1 i z) + _
    abel
  rw [formWedge_antisymm, formWedge_add_exact P (realPartForm f).toSmooth β Γ.Jform
    Γ.Jform_isClosedForm hφs hb, formWedge_antisymm, neg_neg, Γ.formWedge_Jform hH P f, hper]
  have := congrArg (fun l : holForms S →ₗ[ℂ] ℂ => (l f).re) hΓ
  exact congrArg (fun t => 2 * Real.pi * t) this

end Chord

/-! ### The three families as data -/

section Parts

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (P : SmoothChartPartition S) (γ : (ι ⊕ Unit) ⊕ (ι ⊕ Unit) → ChartLoop S)

/-- **(1) Old dual forms** on the fibre: L's dual closed forms, made to vanish near the disks and
extended by `0` over the neck (`TOWER_INTERSECTION_DESIGN.md` §4.2, transfer N5). -/
structure OldDual where
  ω : ι ⊕ ι → SmoothRealForm S
  closed : ∀ x, (ω x).IsClosedForm
  old : ∀ x y, (ω y).chainPeriod (γ (old x)).chain = if x = y then 1 else 0
  core : ∀ y, (ω y).chainPeriod (γ core).chain = 0
  integral : ∀ y (δ : ChartLoop S), ∃ n : ℤ, (ω y).chainPeriod δ.chain = n
  cup : ∀ x y, formWedge S P.toChartPartition (ω x) (ω y) = stdCup x y

/-- **(2) The neck form** `η = dλ(|z|)` (§4.2, N4/N9): zero old periods, `∫_{bNew} η = 1`,
integral periods, and Poincaré duality with the core. -/
structure NeckDual where
  η : SmoothRealForm S
  closed : η.IsClosedForm
  old : ∀ x, η.chainPeriod (γ (old x)).chain = 0
  bnew : η.chainPeriod (γ bnew).chain = 1
  integral : ∀ δ : ChartLoop S, ∃ n : ℤ, η.chainPeriod δ.chain = n
  pd : ∀ β : SmoothRealForm S, β.IsClosedForm →
    formWedge S P.toChartPartition β η = β.chainPeriod (γ core).chain

/-- **(3) A chord loop realizing the new B-loop in the complement of the old loops** (§4.2,
N10/N11): `Γ` has the holomorphic periods of `bNew`, and `J_Γ` has zero periods on the old loops
(which holds once the chord cutoffs miss the old loops: `arcB_cut` and radial avoidance). -/
structure ChordDual [T2Space M] where
  Γ : ChordLoop S
  periods : Γ.chordPeriodL = chainIntegral S (γ bnew)
  old : ∀ x, Γ.Jform.chainPeriod (γ (old x)).chain = 0

variable {P γ}

/-- **Assembly of the three families into `FibreDualData`** (with `J = Jform Γ`; the Poincaré
duality of `J` is `jform_pd`, under the Hodge input). -/
def FibreDualData.ofParts [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]
    (hH : HodgeDecompositionExistsSmooth S) (O : OldDual P γ) (N : NeckDual P γ)
    (C : ChordDual γ) : FibreDualData S γ where
  P := P
  ω := O.ω
  ω_closed := O.closed
  ω_old := O.old
  ω_core := O.core
  ω_integral := O.integral
  ω_cup := O.cup
  η := N.η
  η_closed := N.closed
  η_old := N.old
  η_bnew := N.bnew
  η_integral := N.integral
  η_pd := N.pd
  J := C.Γ.Jform
  J_closed := C.Γ.Jform_isClosedForm
  J_old := C.old
  J_integral := C.Γ.Jform_chainPeriod_mem
  J_pd := jform_pd hH P C.Γ (γ bnew) C.periods

end Parts

/-! ### Codex's loops at a level -/

attribute [local instance] fiberChartedSpace

variable {g d : ℕ}

/-- **Codex's fibre loops** of a level (pushed old loops of `T.oldB`, core, `bNew`), independent of
any fibre-marking input. -/
def codexLoops (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
    (bNew : EmbeddedLoop (stepFib L T.toTowerFay m)) :
    (L.ι ⊕ Unit) ⊕ (L.ι ⊕ Unit) → ChartLoop (stepFib L T.toTowerFay m) :=
  Sum.elim
    (fun a => (fibreA L.B (T.base.N.parameter m) L.S L.hcharts (L.he₁ ▸ L.hcharts L.e₁)
      (L.he₂ ▸ L.hcharts L.e₂) T.oldB.aE a).toChartLoop)
    (fun i => (fibreB L.B (T.base.N.parameter m) L.S L.hcharts (L.he₁ ▸ L.hcharts L.e₁)
      (L.he₂ ▸ L.hcharts L.e₂) T.oldB.bE bNew i).toChartLoop)

/-- **Codex's loops have Codex's functionals** (given the crossing periods of `bNew`). -/
theorem chainIntegral_codexLoops (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
    (bNew : EmbeddedLoop (stepFib L T.toTowerFay m))
    (hcross : CrossingPeriods L.hcharts L.he₁ L.he₂ T.base.N T.base.P m bNew)
    (x : (L.ι ⊕ Unit) ⊕ (L.ι ⊕ Unit)) :
    chainIntegral _ (codexLoops L T m bNew x) = levelPer L T.toTowerFay m x := by
  refine LinearMap.ext fun f => ?_
  have hs := fay_spans L.hcharts L.he₁ L.he₂ T.base.N T.base.F m f
  rw [hs]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rcases x with a | i
  · exact (alpha_w T.oldB m a j).trans (fayA_w L.hcharts L.he₁ L.he₂ T.base.N m a j).symm
  · exact (beta_w T.oldB m bNew hcross i j).trans
      (fayB_w L.hcharts L.he₁ L.he₂ T.base.N T.base.P m i j).symm

/-- For a fibre-marking input on the old loops `T.oldB` with new B-loop `bNew`, the marking loops
are Codex's loops. -/
theorem markingLoops_eq_codexLoops (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
    (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m)
    (haE : I.aE = T.oldB.aE) (hbE : I.bE = T.oldB.bE) :
    markingLoops I.marking = codexLoops L T m I.bNew := by
  funext x
  rcases x with a | i
  · change (fibreA _ _ _ _ _ _ I.aE a).toChartLoop = _
    rw [haE]
    rfl
  · change (fibreB _ _ _ _ _ _ I.bE I.bNew i).toChartLoop = _
    rw [hbE]
    rfl

/-! ### The endgame at one fibre -/

section Inst

variable (L : TowerLevel g d) (T : TowerFay L) (m : ℕ)

instance : CompactSpace (Fiber L.B (stepParam L T m)) := inferInstance
instance : T2Space (Fiber L.B (stepParam L T m)) := inferInstance
instance : PreconnectedSpace (Fiber L.B (stepParam L T m)) := inferInstance
instance : Nonempty (Fiber L.B (stepParam L T m)) := inferInstance

end Inst

/-- The Hodge input on the fibre from (S1) relative to Codex's loops (the spike). -/
theorem fibre_hodge (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
    (bNew : EmbeddedLoop (stepFib L T.toTowerFay m))
    (hS1 : SmoothExactRel (stepFib L T.toTowerFay m) (codexLoops L T m bNew)) :
    HodgeDecompositionExistsSmooth (stepFib L T.toTowerFay m) :=
  hodgeDecompositionExistsSmooth_of_smoothExactRel _ hS1 (by
    rw [stepFib_genus, Fintype.card_sum]; ring)

/-- **Lemma N13 at one fibre**: (S1) on the fibre relative to Codex's loops and the three families
of forms give (α′), (β′), (γ′). -/
theorem levelAnalytic_of_dualData (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
    (bNew : EmbeddedLoop (stepFib L T.toTowerFay m))
    (hcross : CrossingPeriods L.hcharts L.he₁ L.he₂ T.base.N T.base.P m bNew)
    (hS1 : SmoothExactRel (stepFib L T.toTowerFay m) (codexLoops L T m bNew))
    (F : FibreDualData (stepFib L T.toTowerFay m) (codexLoops L T m bNew)) :
    LevelPeriodSymm L T.toTowerFay m ∧ LevelAreaBasis L T.toTowerFay m ∧
      LevelLatticePeriods L T.toTowerFay m := by
  obtain ⟨p, hp⟩ := periodMarking_of_fibreDualData hS1 F
  exact (levelAnalytic_iff L T.toTowerFay m).2
    ⟨p, fun x => (hp x).trans (chainIntegral_codexLoops L T m bNew hcross x)⟩

/-- The same from the three families separately (Hodge from (S1)). -/
theorem levelAnalytic_of_parts (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
    (bNew : EmbeddedLoop (stepFib L T.toTowerFay m))
    (hcross : CrossingPeriods L.hcharts L.he₁ L.he₂ T.base.N T.base.P m bNew)
    (hS1 : SmoothExactRel (stepFib L T.toTowerFay m) (codexLoops L T m bNew))
    (P : SmoothChartPartition (stepFib L T.toTowerFay m))
    (O : OldDual P (codexLoops L T m bNew)) (N : NeckDual P (codexLoops L T m bNew))
    (C : ChordDual (codexLoops L T m bNew)) :
    LevelPeriodSymm L T.toTowerFay m ∧ LevelAreaBasis L T.toTowerFay m ∧
      LevelLatticePeriods L T.toTowerFay m :=
  levelAnalytic_of_dualData L T m bNew hcross hS1
    (FibreDualData.ofParts (fibre_hodge L T m bNew hS1) O N C)

/-! ### The restated residual and its proof from the route-D residuals -/

/-- **The analytic residual, restated with lattice periods** (for `TowerFay3` levels): eventually
(α′), (β′) and (γ′) `LevelLatticePeriods` (what the fibre input consumes, `stepInput3`). -/
def LevelAnalytic3 : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay3 L),
    (∀ᶠ m in atTop, LevelPeriodSymm L T.toTowerFay m) ∧
      (∀ᶠ m in atTop, LevelAreaBasis L T.toTowerFay m) ∧
      ∀ᶠ m in atTop, LevelLatticePeriods L T.toTowerFay m

/-- **Residual ((S1) on the fibre, input-free form of `StepExact`).** -/
def StepExactLoops : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay3 L) (m : ℕ)
    (bNew : EmbeddedLoop (stepFib L T.toTowerFay m)),
    Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) bNew →
    SmoothExactRel (stepFib L T.toTowerFay m) (codexLoops L T.toTowerFay2 m bNew)

/-- The input-free form implies the stated step requirement `StepExact`. -/
theorem stepExact_of_stepExactLoops (h : StepExactLoops) : StepExact := by
  intro g d L T m I haE hbE hb
  rw [markingLoops_eq_codexLoops L T.toTowerFay2 m I haE hbE]
  exact h L T m I.bNew hb

/-- **Residual (the three families of dual forms on the fibre).** Eventually in `m`, for every
neck closure `bNew` of the base arc and every smooth partition of the fibre: L's old dual forms
transferred to the fibre (`OldDual`), the neck form (`NeckDual`) and a chord loop realizing `bNew`
off the old loops (`ChordDual`). -/
def FibreDualResidual : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay3 L), ∀ᶠ m in atTop,
    ∀ bNew : EmbeddedLoop (stepFib L T.toTowerFay m),
      Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) bNew →
      ∀ P : SmoothChartPartition (stepFib L T.toTowerFay m),
        Nonempty (OldDual P (codexLoops L T.toTowerFay2 m bNew)) ∧
          Nonempty (NeckDual P (codexLoops L T.toTowerFay2 m bNew)) ∧
          Nonempty (ChordDual (codexLoops L T.toTowerFay2 m bNew))

/-- **The route-D endgame for the tower**: the restated analytic residual from the neck closures,
their periods, (S1) on the fibres and the three families of dual forms. -/
theorem levelAnalytic3_of (hN : NeckClosing) (hP : ClosurePeriods) (hE : StepExactLoops)
    (hD : FibreDualResidual) : LevelAnalytic3 := by
  intro g d L T
  have h : ∀ᶠ m in atTop, LevelPeriodSymm L T.toTowerFay m ∧ LevelAreaBasis L T.toTowerFay m ∧
      LevelLatticePeriods L T.toTowerFay m := by
    filter_upwards [hN L T.toTowerFay2, hD L T] with m ⟨bNew, hb⟩ hd
    obtain ⟨P⟩ := exists_smoothChartPartition (stepFib L T.toTowerFay m)
    obtain ⟨⟨O⟩, ⟨N⟩, ⟨C⟩⟩ := hd bNew hb P
    exact levelAnalytic_of_parts L T.toTowerFay2 m bNew
      (crossingPeriods_of_closes hP L T.toTowerFay2 m bNew hb) (hE L T m bNew hb) P O N C
  exact ⟨h.mono fun _ h => h.1, h.mono fun _ h => h.2.1, h.mono fun _ h => h.2.2⟩

/-! ### Consumption: the fibre input from lattice periods -/

/-- **The fibre-marking input of the step from (γ′) lattice periods** (the `LevelLatticePeriods`
form of `stepInput`). -/
def stepInput3 (hP : ClosurePeriods) (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
    (bNew : EmbeddedLoop (stepFib L T.toTowerFay m))
    (hb : Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) bNew)
    (h1 : LevelPeriodSymm L T.toTowerFay m) (h2 : LevelAreaBasis L T.toTowerFay m)
    (h3 : LevelLatticePeriods L T.toTowerFay m) :
    FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m :=
  mkInput T.base.F T.oldB m bNew (crossingPeriods_of_closes hP L T m bNew hb) h1 h2 h3

/-- `stepInput` and `stepInput3` agree when both apply. -/
theorem stepInput_eq_stepInput3 (hP : ClosurePeriods) (L : TowerLevel g d) (T : TowerFay2 L)
    (m : ℕ) (bNew : EmbeddedLoop (stepFib L T.toTowerFay m)) (hb) (h1 h2)
    (h3 : LevelAbelJacobiMod L T.toTowerFay m) :
    stepInput hP L T m bNew hb h1 h2 h3 =
      stepInput3 hP L T m bNew hb h1 h2 (levelLatticePeriods_of L T.toTowerFay m h3) := rfl

/-- **Eventual fibre markings of every `TowerFay3` level** from the restated residual. -/
theorem eventualFibreMarkings3 (hN : NeckClosing) (hP : ClosurePeriods) (hA : LevelAnalytic3)
    (L : TowerLevel g d) (T : TowerFay3 L) : EventualFibreMarkings L T.toTowerFay := by
  obtain ⟨h1, h2, h3⟩ := hA L T
  refine eventualFibreMarkings_of L T.toTowerFay ⟨T.oldB⟩ h1 h2 h3 ?_
  filter_upwards [hN L T.toTowerFay2, eventually_closure_spin L T.toTowerFay2] with m ⟨bNew, hb⟩ hs
  exact ⟨bNew, crossingPeriods_of_closes hP L T.toTowerFay2 m bNew hb, hs bNew hb⟩

/-- **End-to-end**: eventual fibre markings of every `TowerFay3` level from the route-D residuals. -/
theorem eventualFibreMarkings_of_routeD (hN : NeckClosing) (hP : ClosurePeriods)
    (hE : StepExactLoops) (hD : FibreDualResidual) (L : TowerLevel g d) (T : TowerFay3 L) :
    EventualFibreMarkings L T.toTowerFay :=
  eventualFibreMarkings3 hN hP (levelAnalytic3_of hN hP hE hD) L T

end ArithCoh.Jorgenson.Degeneration.TowerDual
