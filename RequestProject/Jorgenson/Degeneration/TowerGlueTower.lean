module

public import RequestProject.Jorgenson.Degeneration.TowerGlueFibre
public import RequestProject.Jorgenson.Degeneration.TowerFay2Data

/-!
# Tower gluing (N6) in the tower's terms

The neck closures `Closes A τ bNew` of the tower data (`TowerFay2Data`) are new B-loops
(`IsNewLoop`), so (S1) relative to the old marking loops on a level gives (S1) on the plumbed
fibre `pairFib` relative to the pushed old loops, the core circle and `bNew`
(`s1_pairFib_of_s1_base`).
-/

@[expose] public noncomputable section

open Set Complex

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.TowerGlue

open ArithCoh.Theta ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.FibreMarking ArithCoh.Jorgenson.Degeneration.TowerFay2
  ArithCoh.Jorgenson.Degeneration.TowerIntersectionSpike

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {r₁ r₂ : S.ι}
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hr₁ : S.chart r₁ = R.first) (hr₂ : S.chart r₂ = R.second)

/-- **Neck closures of crossing arcs are new B-loops.** -/
theorem isNewLoop_of_closes {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : ArcGeom S R r hr hr1)
    (τ : Parameter) (bNew : EmbeddedLoop (pairFib hcharts hr₁ hr₂ τ))
    (h : Closes hcharts hr₁ hr₂ A τ bNew) : IsNewLoop bNew.toChartLoop := by
  obtain ⟨hlen, hseg, hlast, φ, hφ0, hφ1, -, -, hcurve⟩ := h
  have hr0 : 0 < r := by linarith
  have hk : Fin.cast (congrArg (· + 1) hlen.symm) (Fin.last (A.n + 1)) = Fin.last bNew.len :=
    Fin.ext (by simp [hlen])
  rw [hk] at hlast hcurve
  refine ⟨fun k => ⟨A.chain.index (Fin.cast hlen k), ?_⟩, hlast, ?_, ?_⟩
  · have h1 := (hseg (Fin.cast hlen k)).1
    have hk' : Fin.cast (congrArg (· + 1) hlen.symm) (Fin.cast hlen k).castSucc = k.castSucc :=
      Fin.ext rfl
    rw [hk'] at h1
    exact h1
  · change 1 / 4 < ‖bNew.chain.curve (Fin.last bNew.len) 0‖
    rw [hcurve]
    simp only [hφ0, neckCrossing_zero τ r hr0, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0]
    exact hr
  · change 1 / 4 < ‖τ.value / bNew.chain.curve (Fin.last bNew.len) 1‖
    rw [hcurve]
    simp only [hφ1, neckCrossing_one τ r hr0]
    have hτ := τ.nonzero
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    rw [div_div_cancel₀ hτ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hr

/-- **(S1) on the plumbed fibre of a tower level from (S1) on the level.** Let the old loops
`E x` be exterior embedded loops of the base pair, with (S1) on the level relative to their base
readings `toBaseLoop (E x)`. Let `bNew` be a neck closure of a crossing arc `A`. Then (S1) holds on
the fibre `pairFib hcharts hr₁ hr₂ τ` relative to the pushed loops `pushLoop (E x)`, the core
circle `coreLoop` and `bNew`. -/
theorem s1_pairFib_of_s1_base {κ : Type}
    (E : κ → EmbeddedLoop (openAtlas S R.exterior R.exterior_nonempty))
    (hS1 : SmoothExactRel S fun x =>
      (toBaseLoop S R.exterior R.exterior_nonempty (E x)).toChartLoop)
    {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : ArcGeom S R r hr hr1) (τ : Parameter)
    (bNew : EmbeddedLoop (pairFib hcharts hr₁ hr₂ τ)) (h : Closes hcharts hr₁ hr₂ A τ bNew) :
    SmoothExactRel (pairFib hcharts hr₁ hr₂ τ)
      (Sum.elim (fun x => (pushLoop R τ S hcharts (hr₁ ▸ hcharts r₁) (hr₂ ▸ hcharts r₂)
          (E x)).toChartLoop)
        ![(coreLoop R τ S hcharts (hr₁ ▸ hcharts r₁) (hr₂ ▸ hcharts r₂)).toChartLoop,
          bNew.toChartLoop]) :=
  s1_fibre_of_s1_base hr₁ hr₂ (fun x => (E x).toChartLoop) hS1 bNew.toChartLoop
    (isNewLoop_of_closes hcharts hr₁ hr₂ A τ bNew h)

end ArithCoh.Jorgenson.Degeneration.TowerGlue
