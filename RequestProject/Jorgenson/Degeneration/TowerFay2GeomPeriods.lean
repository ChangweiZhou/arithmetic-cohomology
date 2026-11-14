module

public import RequestProject.Jorgenson.Degeneration.TowerFay2Step
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking0Loop
public import RequestProject.Jorgenson.Degeneration.FayArbitraryExteriorReduction

/-!
# The periods of a neck closure (`ClosurePeriods`)

A neck closure `bNew` of an arc `A` (`Closes`) consists of the pushed segments of `A` followed by
a monotone C¹ reparametrization of Codex's neck crossing. Hence for every fibre differential `ω`

`∫_{bNew} ω = ∫_{A} ω|_ext + ∫ neckCrossing τ r`

(`closes_integral`), and for an arc datum the exterior part is that of Codex's crossing chain
(`ArcDatum.periods` applied to the exterior restriction `arbitraryExteriorRestriction ω`). This
proves the residual **`closurePeriods : ClosurePeriods`**.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay2

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Fay
  ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.FibreMarking
  ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.MarkingLift

attribute [local instance] fiberChartedSpace

section General

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {r₁ r₂ : S.ι}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hr₁ : S.chart r₁ = R.first) (hr₂ : S.chart r₂ = R.second)

/-- The neck period is invariant under a C¹ monotone reparametrization fixing `0, 1`. -/
theorem period_neck_reparam (τ : Parameter) {r : ℝ} (hr : 1 / 4 < r) (hr1 : r < 1)
    (ω : Differential (pairFib hcharts hr₁ hr₂ τ) ℂ) (φ : ℝ → ℝ) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (hφ : ContDiff ℝ 1 φ) (hmono : StrictMonoOn φ (Icc 0 1)) :
    period ω (Sum.inr ()) (fun t => neckCrossing τ r (φ t)) =
      period ω (Sum.inr ()) (neckCrossing τ r) := by
  have hmap : MapsTo φ (Icc 0 1) (Icc 0 1) := by
    intro t ht
    have m := hmono.monotoneOn
    have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    exact ⟨h0 ▸ m z ht ht.1, h1 ▸ m ht o ht.2⟩
  have hd : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    ((hφ.differentiable (by norm_num)) t).hasDerivAt
  apply PairZero.period_comp_reparam ω (Sum.inr ()) (neckCrossing τ r) (neckCrossing_smooth τ r)
    _ φ (deriv φ) hd hφ.continuous_deriv_one h0 h1 hmap
  intro t ht
  change neckCrossing τ r t ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target
  rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  exact neckCrossing_mem τ r (by linarith) hr1 (by linarith [τ.small]) ht

/-- The integral of a chain of length `n + 1` whose first `n + 1` segments are pushed exterior
segments of `C` and whose last segment is a reparametrized neck crossing. -/
theorem integral_of_closes_aux (τ : Parameter) {r : ℝ} (hr : 1 / 4 < r) (hr1 : r < 1) {n len : ℕ}
    (C : ChartChain (openAtlas S R.exterior R.exterior_nonempty) n)
    (D : ChartChain (pairFib hcharts hr₁ hr₂ τ) len) (h : len = n + 1)
    (hseg : ∀ k : Fin (n + 1),
      D.index (Fin.cast (congrArg (· + 1) h.symm) k.castSucc) = Sum.inl (C.index k) ∧
        D.curve (Fin.cast (congrArg (· + 1) h.symm) k.castSucc) = C.curve k)
    (hlast : D.index (Fin.cast (congrArg (· + 1) h.symm) (Fin.last (n + 1))) = Sum.inr ())
    (φ : ℝ → ℝ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (hφ : ContDiff ℝ 1 φ)
    (hmono : StrictMonoOn φ (Icc 0 1))
    (hcurve : D.curve (Fin.cast (congrArg (· + 1) h.symm) (Fin.last (n + 1))) =
      fun t => neckCrossing τ r (φ t))
    (ω : Differential (pairFib hcharts hr₁ hr₂ τ) ℂ) :
    D.integral ω = C.integral (arbitraryExteriorRestriction R τ S hcharts _ _ ω) +
      period ω (Sum.inr ()) (neckCrossing τ r) := by
  subst h
  simp only [Fin.cast_eq_self] at hseg hlast hcurve
  unfold ChartChain.integral
  rw [Fin.sum_univ_castSucc, hlast, hcurve, period_neck_reparam hcharts hr₁ hr₂ τ hr hr1 ω φ h0 h1
    hφ hmono]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hseg k).1, (hseg k).2]
  rfl

/-- **The integral of a neck closure**: the exterior arc part plus the neck crossing. -/
theorem closes_integral {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : ArcGeom S R r hr hr1)
    (τ : Parameter) (bNew : ArithCoh.Theta.EmbeddedLoop (pairFib hcharts hr₁ hr₂ τ))
    (hb : Closes hcharts hr₁ hr₂ A τ bNew) (ω : Differential (pairFib hcharts hr₁ hr₂ τ) ℂ) :
    bNew.chain.integral ω =
      A.chain.integral (arbitraryExteriorRestriction R τ S hcharts _ _ ω) +
        period ω (Sum.inr ()) (neckCrossing τ r) := by
  obtain ⟨h, hseg, hlast, φ, h0, h1, hφ, hmono, hcurve⟩ := hb
  exact integral_of_closes_aux hcharts hr₁ hr₂ τ hr hr1 A.chain bNew.chain h hseg hlast φ h0 h1 hφ
    hmono hcurve ω

/-- **A neck closure of an arc datum has the periods of Codex's crossing B-chain**, on every
differential of the fibre. -/
theorem closes_integral_crossing {L0 : Type} [Fintype L0] [DecidableEq L0] {Ω : Matrix L0 L0 ℂ}
    (D : SeedFay S R r₁ r₂ Ω) (A : ArcDatum D)
    (τ : Parameter) (bNew : ArithCoh.Theta.EmbeddedLoop (pairFib hcharts hr₁ hr₂ τ))
    (hb : Closes hcharts hr₁ hr₂ A.toArcGeom τ bNew)
    (ω : Differential (pairFib hcharts hr₁ hr₂ τ) ℂ) :
    bNew.chain.integral ω = (D.P.crossing.chartChain R τ S hcharts _ _).integral ω := by
  rw [closes_integral hcharts hr₁ hr₂ A.toArcGeom τ bNew hb ω, A.periods,
    CrossingArc.chartChain_integral]
  rfl

end General

/-- **Residual `ClosurePeriods`, proved.** -/
theorem closurePeriods : ClosurePeriods := by
  intro g d L T m bNew hb ω
  exact closes_integral_crossing L.hcharts L.he₁ L.he₂ T.base T.arcs.arcB _ bNew hb ω

end ArithCoh.Jorgenson.Degeneration.TowerFay2
