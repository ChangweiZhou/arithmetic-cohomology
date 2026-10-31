module

public import RequestProject.Jorgenson.Degeneration.TowerFayStep

/-!
# Splitting the seed residual `SeedLift`: sewing of kernels with poles in a reserved disk

`SeedLift` asks, on the `m`-th plumbing fibre of a level `L` (plumbed at `L.B`), for seed data
w.r.t. a reserved pair `R` of `L` read on the fibre (`secondLevelCharts τ R`). We split it into

* **`KernelSewing`** (the analytic core, "generalized Fay sewing"): from seed data of `L` w.r.t.
  `R` (third-kind seed and Cauchy kernels with poles in the `R`-disks), eventually in `m`, an
  **unnormalized lifted seed family** (`LiftedKernels`) on the fibre: fixed scalar kernel data
  w.r.t. the lifted pair for every index of `(L.ι ⊕ Unit) ⊕ Unit`, with the residues of a seed
  collection, whose first-kind seeds are Codex's plumbing forms `T.base.N.form … m a` restricted to
  the exterior of the lifted disks. The `R`-disks are disjoint from the neck, so the sewing of
  `L`'s `R`-kernels across the `B`-neck is the same Neumann series as Codex's (same kernel columns
  at the `B` circles), applied to seeds holomorphic near `B`; the `R`-poles are carried unchanged.
* **`LiftCompletion`** (normalization and periods): an unnormalized family gives lifted seed data —
  A-cycles in the exterior of the lifted disks with Codex's A-periods, A-normalization of the
  third-kind seed and the kernels by subtracting Codex's normalized forms, the fixed first-kind
  basis (extension of regular exterior forms across the lifted disks + `geometric_expansion`),
  the crossing arc through the lifted disks and the bilinear coupling, period matrix `codexΩ`.

`seedLift_of_sewing_completion : KernelSewing → LiftCompletion → SeedLift`.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairTower

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.IteratedPlumbing
open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.Differentials

attribute [local instance] fiberChartedSpace

variable {g d : ℕ}

/-- **The unnormalized lifted seed family** on the `m`-th fibre of `L` w.r.t. the lifted
reserved pair `R`: the output of sewing `L`'s `R`-seed data across the `B`-neck. Indices
`inl a` (`a : L.ι ⊕ Unit`): first-kind seeds, which are Codex's normalized plumbing forms
restricted to the exterior of the lifted disks; `inr ()`: the third-kind seed with residues
`±1/(2πi)` at the lifted reserved points. -/
structure LiftedKernels (L : TowerLevel g d) (T : TowerFay L) (m : ℕ)
    (R : ReservedCharts L.B L.S) where
  data : (L.ι ⊕ Unit) ⊕ Unit → FixedScalarKernelData (secondLevelCharts (stepParam L T m) R)
    (plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond)
    (Sum.inl R.r₁) (Sum.inl R.r₂)
  seedResidues : ∀ j, (data j).residue =
    if j = Sum.inr () then 1 / (((2 * Real.pi : ℝ) : ℂ) * Complex.I) else 0
  firstKind : ∀ a, (data (Sum.inl a)).seed =
    restrict (T.base.N.form L.hcharts L.hfirst L.hsecond m a)
      (secondLevelCharts (stepParam L T m) R).exterior
      (secondLevelCharts (stepParam L T m) R).exterior_nonempty

/-- **Residual (generalized Fay sewing of kernels with poles in a reserved disk).** -/
def KernelSewing : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay L) (R : ReservedCharts L.B L.S),
    SeedFay L.S R.R R.r₁ R.r₂ (ArithCoh.Theta.periodMatrix L.S T.mB) →
      ∀ᶠ m in atTop, Nonempty (LiftedKernels L T m R)

/-- **Residual (normalization, first-kind basis, B-periods of the lifted family).** -/
def LiftCompletion : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) (R : ReservedCharts L.B L.S),
    LiftedKernels L T m R → Nonempty (LiftedSeedFay L T m R)

/-- **`SeedLift` from sewing and completion.** -/
theorem seedLift_of_sewing_completion (hK : KernelSewing) (hC : LiftCompletion) : SeedLift := by
  intro g d L T R hR
  filter_upwards [hK L T R hR] with m ⟨K⟩
  exact hC L T m R K

end ArithCoh.Jorgenson.Degeneration.PairTower
