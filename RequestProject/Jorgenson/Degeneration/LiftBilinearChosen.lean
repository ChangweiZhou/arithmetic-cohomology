module

public import RequestProject.Jorgenson.Degeneration.LiftCompletion
public import RequestProject.Jorgenson.Degeneration.KernelSewing

/-!
# The bilinear coupling with *chosen* B-chains

`LiftCompletion.LiftBilinear` asks for the third-kind bilinear coupling for **every** family of
closed exterior chains `bChain` with Codex's B-periods. The only information on such a chain is its
periods against *global holomorphic* differentials of the fibre, while the third-kind seed has
poles at the lifted reserved points: adding to `bChain i` a small loop in the annulus
`1/4 < |z| < 1` of a lifted disk changes no holomorphic period but shifts
`∫_{bChain i} ω₃` by `2πi · (1/(2πi)) = 1`. So `LiftBilinear` contains, besides the analytic
Riemann bilinear relation, the topological statement that closed chains with equal holomorphic
periods are homologous in the fibre (injectivity of `H₁(X; ℤ) → ℂ^g`), up to loops around the
punctures, and that the crossing arc can absorb the resulting integer shifts (by A-cycles).

`LiftCompletion` only needs **some** B-chains. We isolate the residual actually needed:

* `LiftBilinearChosen`: for a normalized seed collection on the fibre as in `LiftBilinear`, there
  exist closed exterior B-chains with Codex's B-periods *and* a crossing arc with the bilinear
  coupling.
* `liftBilinearChosen_of_liftBilinear : ChainDeformation → LiftBilinear → LiftBilinearChosen`
  (it is weaker).
* `liftCompletion_of_chosen : ChainDeformation → LiftBilinearChosen → LiftCompletion`.
* `seedLift_of_chosen : ChainDeformation → LiftBilinearChosen → SeedLift` (with the proved
  `kernelSewing`).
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

/-- **Residual (third-kind bilinear coupling on the plumbed fibre, chosen B-chains).** For a
normalized seed collection on the `m`-th fibre w.r.t. the lifted pair whose first-kind seeds are
Codex's forms and whose A-chains have Codex's A-periods, there are closed exterior chains with
Codex's B-periods and a crossing arc through the lifted disks with the bilinear coupling of the
normalized third-kind seed. -/
def LiftBilinearChosen : Prop :=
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
    ∃ (bSeg : L.ι ⊕ Unit → ℕ)
      (bChain : ∀ i, ChartChain (openAtlas
        (plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond)
        (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty) (bSeg i)),
      (∀ i, (bChain i).finish = (bChain i).start) ∧
      (∀ i (ω : Differential
          (plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond) ℂ),
        (bChain i).integral (restrict ω (secondLevelCharts (stepParam L T m) R).exterior
          (secondLevelCharts (stepParam L T m) R).exterior_nonempty) =
          (T.base.N.bCycles T.base.P L.hcharts L.hfirst L.hsecond m i).integral ω) ∧
      ∃ (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1)
        (c : CrossingArc (secondLevelCharts (stepParam L T m) R)
          (plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond)
          r hr hr1),
        ∀ i, (bChain i).integral (N.data (Sum.inr ())).seed =
          c.chain.integral (N.data (Sum.inl i)).seed +
            regularCrossingLimit (N.fixed (Sum.inl i)).seedCoefficients r

/-- `LiftBilinear` (all B-chains) implies `LiftBilinearChosen` (some B-chains), the B-chains
being Codex's B-cycles moved off the lifted disks. -/
theorem liftBilinearChosen_of_liftBilinear (hD : ChainDeformation) (hB : LiftBilinear) :
    LiftBilinearChosen := by
  intro g d L T m R N hNseed hA
  have h₁ := (N.data (Sum.inr ())).first_chart
  have h₂ := (N.data (Sum.inr ())).second_chart
  have hBc := fun i => hD _ _ _ _ h₁ h₂ (T.base.N.bCycles T.base.P L.hcharts L.hfirst L.hsecond m i)
    (T.base.N.bCycles_closed T.base.P L.hcharts L.hfirst L.hsecond m i)
  choose bSeg bChain bClosed bTr using hBc
  exact ⟨bSeg, bChain, bClosed, bTr, hB L T m R N hNseed hA bSeg bChain bClosed bTr⟩

/-- **`LiftCompletion` from the chain deformation and the chosen-chain bilinear coupling.** -/
theorem liftCompletion_of_chosen (hD : ChainDeformation) (hB : LiftBilinearChosen) :
    LiftCompletion := by
  intro g d L T m R K
  have h₁ := (K.data (Sum.inr ())).first_chart
  have h₂ := (K.data (Sum.inr ())).second_chart
  have hA := fun a => hD _ _ _ _ h₁ h₂ (T.base.N.aCycles L.hcharts L.hfirst L.hsecond m a)
    (T.base.N.aCycles_closed L.hcharts L.hfirst L.hsecond m a)
  choose aSeg aChain aClosed aTr using hA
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
  let F : FixedNormalizedFirstKindBasis (secondLevelCharts (stepParam L T m) R)
      (plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond)
      (Sum.inl R.r₁) (Sum.inl R.r₂) N.oldSegments N.oldA :=
    firstKindOfExpansion _ aSeg aChain hAn (extendsRegular h₁ h₂)
      (fun η i z hz => fibre_expansion L T m _ aSeg aChain aTr η i z hz)
  obtain ⟨bSeg, bChain, bClosed, bTr, r, hr, hr1, c, hcoup⟩ := hB L T m R N hNseed aTr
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

/-- **`SeedLift`** from the chain deformation and the chosen-chain bilinear coupling (kernel
sewing is proved). -/
theorem seedLift_of_chosen (hD : ChainDeformation) (hB : LiftBilinearChosen) : SeedLift :=
  seedLift_of_sewing_completion kernelSewing (liftCompletion_of_chosen hD hB)

end ArithCoh.Jorgenson.Degeneration.LiftCompletion
