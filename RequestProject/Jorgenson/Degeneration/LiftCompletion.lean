module

public import RequestProject.Jorgenson.Degeneration.LiftCompletionExtend

/-!
# `LiftCompletion` from two named residuals

From an unnormalized lifted kernel family `K : LiftedKernels L T m R` on the `m`-th plumbing fibre
we build the full lifted seed data `LiftedSeedFay L T m R`:

* **A- and B-chains** in the exterior of the lifted disks: Codex's closed A-cycles
  `T.base.N.aCycles … m a` and B-cycles `T.base.N.bCycles T.base.P … m i` of the fibre, moved off
  the two lifted deleted disks without changing any period of a global differential
  (residual **`ChainDeformation`**, a generic local statement: Cauchy's theorem in the marked
  disk charts);
* **A-normalization** (`normalizeFamily`, proved): the third-kind seed and all kernels corrected by
  Codex's normalized forms with their A-periods; the first-kind seeds stay Codex's forms;
* **the fixed first-kind basis** (`firstKindOfExpansion`, proved): Codex's forms; completeness from
  the extension of regular exterior differentials across the lifted disks (`extendsRegular`,
  proved) and `TowerFay.geometric_expansion`;
* **B-period data**: old B-chains as above, period matrix `codexΩ L T m` (proved); the crossing
  arc through the lifted disks and the third-kind bilinear coupling (residual
  **`LiftBilinear`**, the Riemann bilinear relation for the normalized third-kind seed on the
  fibre).

Main result: `liftCompletion_of_residuals : ChainDeformation → LiftBilinear → LiftCompletion`.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.LiftCompletion

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.IteratedPlumbing
open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.PairTower

attribute [local instance] fiberChartedSpace

/-- **Residual (moving closed chains off the marked disks).** On any surface with a finite
holomorphic atlas and marked charts `B` belonging to the atlas, every closed chart chain can be
replaced by a closed chart chain in the exterior of the two deleted disks with the same period for
every global holomorphic differential. (The marked charts contain the closed unit disks, and
global differentials are holomorphic there, so the parts of the chain near a deleted disk can be
pushed into the annulus `1/4 < |z| < 1` by Cauchy's theorem in that chart.) -/
def ChainDeformation : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] (S : FiniteHolAtlas X) (B : BaseCharts X)
    (e₁ e₂ : S.ι), S.chart e₁ = B.first → S.chart e₂ = B.second →
    ∀ {n : ℕ} (C : ChartChain S n), C.finish = C.start →
      ∃ (n' : ℕ) (C' : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n'),
        C'.finish = C'.start ∧
          ∀ ω : Differential S ℂ, C'.integral (restrict ω B.exterior B.exterior_nonempty) =
            C.integral ω

/-- **Residual (third-kind bilinear coupling on the plumbed fibre).** For a normalized seed
collection on the `m`-th fibre w.r.t. the lifted pair whose first-kind seeds are Codex's forms
and whose A-chains have Codex's A-periods, and for closed exterior chains with Codex's B-periods,
there is a crossing arc through the lifted disks with the bilinear coupling of the normalized
third-kind seed (Riemann's bilinear relation `∫_{B_i} ω₃ = ∫_{p₂}^{p₁} ω_i`). -/
def LiftBilinear : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) (R : ReservedCharts L.B L.S)
    (N : NormalizedSeedCollection (ι := L.ι ⊕ Unit) (secondLevelCharts (stepParam L T m) R)
      (plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond)
      (Sum.inl R.r₁) (Sum.inl R.r₂)),
    (∀ a, (N.data (Sum.inl a)).seed =
      restrict (T.base.N.form L.hcharts L.hfirst L.hsecond m a)
        (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty) →
    (∀ a (ω : Differential
        (plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond) ℂ),
      (N.oldA a).integral (restrict ω (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty) =
        (T.base.N.aCycles L.hcharts L.hfirst L.hsecond m a).integral ω) →
    ∀ (bSeg : L.ι ⊕ Unit → ℕ)
      (bChain : ∀ i, ChartChain (openAtlas
        (plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond)
        (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty) (bSeg i)),
    (∀ i, (bChain i).finish = (bChain i).start) →
    (∀ i (ω : Differential
        (plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond) ℂ),
      (bChain i).integral (restrict ω (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty) =
        (T.base.N.bCycles T.base.P L.hcharts L.hfirst L.hsecond m i).integral ω) →
    ∃ (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1)
      (c : CrossingArc (secondLevelCharts (stepParam L T m) R)
        (plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond)
        r hr hr1),
      ∀ i, (bChain i).integral (N.data (Sum.inr ())).seed =
        c.chain.integral (N.data (Sum.inl i)).seed +
          regularCrossingLimit (N.fixed (Sum.inl i)).seedCoefficients r

/-- The expansion of a global differential on the fibre by its A-periods on chains with Codex's
A-periods (from `TowerFay.geometric_expansion`). -/
theorem fibre_expansion {g d : ℕ} (L : TowerLevel g d) (T : TowerFay L) (m : ℕ)
    {U : TopologicalSpace.Opens (Fiber L.B (stepParam L T m))} (hU : Nonempty U)
    (aSeg : L.ι ⊕ Unit → ℕ)
    (aChain : ∀ a, ChartChain (openAtlas
      (plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond) U hU)
      (aSeg a))
    (hTr : ∀ a (ω : Differential
        (plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond) ℂ),
      (aChain a).integral (restrict ω U hU) =
        (T.base.N.aCycles L.hcharts L.hfirst L.hsecond m a).integral ω)
    (η : Differential
      (plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond) ℂ)
    (i) (z : ℂ) (hz : z ∈ ((plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts
      L.hfirst L.hsecond).chart i).target) :
    coefficient η i z = ∑ a, (aChain a).integral (restrict η U hU) *
      coefficient (T.base.N.form L.hcharts L.hfirst L.hsecond m a) i z := by
  have h := TowerFay.geometric_expansion L T m η
  have h' : classOf _ η = classOf _ (∑ a,
      (T.base.N.aCycles L.hcharts L.hfirst L.hsecond m a).integral η •
        T.base.N.form L.hcharts L.hfirst L.hsecond m a) := by
    rw [h, map_sum]
    simp only [map_smul]
    rfl
  rw [(classOf_eq_iff _ _).mp h' i z hz]
  change coeffLM _ i z _ = _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, hTr]
  rfl

/-- **`LiftCompletion` from the chain deformation and the bilinear coupling.** -/
theorem liftCompletion_of_residuals (hD : ChainDeformation) (hB : LiftBilinear) :
    LiftCompletion := by
  intro g d L T m R K
  -- the chart identities of the lifted pair
  have h₁ := (K.data (Sum.inr ())).first_chart
  have h₂ := (K.data (Sum.inr ())).second_chart
  -- A- and B-chains in the exterior of the lifted disks
  have hA := fun a => hD _ _ _ _ h₁ h₂ (T.base.N.aCycles L.hcharts L.hfirst L.hsecond m a)
    (T.base.N.aCycles_closed L.hcharts L.hfirst L.hsecond m a)
  have hBc := fun i => hD _ _ _ _ h₁ h₂ (T.base.N.bCycles T.base.P L.hcharts L.hfirst L.hsecond m i)
    (T.base.N.bCycles_closed T.base.P L.hcharts L.hfirst L.hsecond m i)
  choose aSeg aChain aClosed aTr using hA
  choose bSeg bChain bClosed bTr using hBc
  -- normalization
  have hAn : ∀ a b, (aChain a).integral
      (restrict (T.base.N.form L.hcharts L.hfirst L.hsecond m b)
        (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty) = if a = b then 1 else 0 := by
    intro a b
    rw [aTr]
    exact TowerFay.a_periods L T m a b
  let N := normalizeFamily K.data (T.base.N.form L.hcharts L.hfirst L.hsecond m) aSeg aChain hAn
    aClosed K.seedResidues
  have hNseed : ∀ a, (N.data (Sum.inl a)).seed =
      restrict (T.base.N.form L.hcharts L.hfirst L.hsecond m a)
        (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty :=
    normalizeFamily_seed_inl K.data _ aSeg aChain hAn K.firstKind aClosed K.seedResidues
  -- the fixed first-kind basis
  let F : FixedNormalizedFirstKindBasis (secondLevelCharts (stepParam L T m) R)
      (plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond)
      (Sum.inl R.r₁) (Sum.inl R.r₂) N.oldSegments N.oldA :=
    firstKindOfExpansion _ aSeg aChain hAn (extendsRegular h₁ h₂)
      (fun η i z hz => fibre_expansion L T m _ aSeg aChain aTr η i z hz)
  -- the bilinear coupling
  obtain ⟨r, hr, hr1, c, hcoup⟩ := hB L T m R N hNseed aTr bSeg bChain bClosed bTr
  let P : FixedBPeriodData N r hr hr1 :=
    { oldSegments := bSeg
      oldB := bChain
      oldB_closed := bClosed
      crossing := c
      bilinearCoupling := hcoup }
  refine ⟨{ N := N, F := F, r := r, hr := hr, hr1 := hr1, P := P, hΩ := ?_ }⟩
  funext i j
  change (bChain i).integral (N.data (Sum.inl j)).seed = _
  rw [hNseed j, bTr]
  rfl

/-- **`SeedLift`** from the kernel sewing and the two residuals of the completion. -/
theorem seedLift_of_residuals (hK : KernelSewing) (hD : ChainDeformation) (hB : LiftBilinear) :
    SeedLift :=
  seedLift_of_sewing_completion hK (liftCompletion_of_residuals hD hB)

end ArithCoh.Jorgenson.Degeneration.LiftCompletion
