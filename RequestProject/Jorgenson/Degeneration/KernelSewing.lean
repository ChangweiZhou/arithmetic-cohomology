module

public import RequestProject.Jorgenson.Degeneration.KernelSewingAssembly

/-!
# `KernelSewing` holds

The seeds of the lifted family: the third-kind seed is `K.seed` sewn across the `B`-neck
(`seed₃`); the first-kind seeds are Codex's forms restricted to the exterior of the lifted
disks. Together with the sewn kernels (`liftedData`) this is `LiftedKernels L T m R` for every
`m` (`liftedKernels`), whence `PairTower.kernelSewing : PairTower.KernelSewing`.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Filter

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.KernelSewing

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.IteratedPlumbing ArithCoh.Jorgenson.Degeneration.PairTower

attribute [local instance] fiberChartedSpace

variable {g d : ℕ}

section Seeds

variable (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) (R : ReservedCharts L.B L.S)
variable (K : FixedScalarKernelData R.R L.S R.r₁ R.r₂)

/-! ### The third-kind seed -/

/-- The regular parts of `K.seed` at the `B`-charts. -/
def f₃ : Fin 2 → ℂ → ℂ := fun i z => coefficient K.seed (eB L i) z

theorem f₃_holo (i : Fin 2) : DifferentiableOn ℂ (f₃ L R K i) (Metric.closedBall 0 1) :=
  (coefficient_holomorphic K.seed (eB L i)).mono (closedBall_sub_eB L R i)

/-- The solved coefficients of the third-kind seed. -/
def a₃ : CoeffSpace := sewnCoeffs (bData L T) (f₃ L R K) (f₃_holo L R K) (stepParam L T m).value

theorem seed₃_localCov :
    LocalCov (liftAtlas L T m) (liftW L T m R)
      (Sum.elim (sewnFamily (B := L.B) (S := L.S) (bData L T) (fun k z => coefficient K.seed k z) (a₃ L T m R K)
          (stepParam L T m).value (bData_valid L T m).1)
        (fun _ => sewnDifferential (stepParam L T m) 0 (coefficientFunction (a₃ L T m R K) 0)
          (coefficientFunction (a₃ L T m R K) 1))) :=
  sewn_localCov (bData L T) L.he₁ L.he₂ L.hcharts L.hfirst L.hsecond
    (R.R.exterior : Set L.X) (fun k z => coefficient K.seed k z)
    (LocalCov.of_openAtlasDifferential R.R.exterior_nonempty K.seed) 0 (f₃ L R K)
    (f₃_holo L R K)
    (fun x _ _ => by simp [f₃, eB])
    (fun x _ _ => by simp [f₃, eB])
    (stepParam L T m) (bData_valid L T m).1 (bData_valid L T m).2 (liftW L T m R)
    (liftW_neck L T m R) (liftW_over L T m R)

/-- **The sewn third-kind seed** on the exterior of the lifted disks. -/
def seed₃ : Differential (openAtlas (liftAtlas L T m) (liftW L T m R)
    (secondLevelCharts (stepParam L T m) R).exterior_nonempty) ℂ :=
  (seed₃_localCov L T m R K).toOpenAtlasDifferential _

/-- Its regular parts at the lifted reserved charts. -/
def sr₃ (i : Fin 2) (z : ℂ) : ℂ :=
  K.seedRegular i z + correction (bData L T) (a₃ L T m R K) (stepParam L T m).value
    (bData_valid L T m).1 (rB L R i) z

theorem sr₃_holo (i : Fin 2) : DifferentiableOn ℂ (sr₃ L T m R K i) (Metric.closedBall 0 1) :=
  (K.seedRegular_holomorphic i).add
    ((correction_holomorphic (bData L T) (a₃ L T m R K) (stepParam L T m).value
      (bData_valid L T m).1 (rB L R i) (rB_source_sub L R i)).mono (closedBall_sub_rB L R i))

/-- The third-kind member of the lifted family. -/
def data₃ : FixedScalarKernelData (secondLevelCharts (stepParam L T m) R) (liftAtlas L T m)
    (Sum.inl R.r₁) (Sum.inl R.r₂) :=
  liftedData L T m R K (seed₃ L T m R K) K.residue (sr₃ L T m R K) (sr₃_holo L T m R K)
    (fun x hx hlt => by
      obtain ⟨x₀, hs, hv⟩ := point_first L T m R x hx
      rw [hv] at hlt ⊢
      have h := K.seed_first x₀ hs hlt
      change coefficient K.seed R.r₁ (R.R.first x₀) + _ = _ / _ + (K.seedRegular 0 _ + _)
      rw [h, add_assoc]
      rfl)
    (fun x hx hlt => by
      obtain ⟨x₀, hs, hv⟩ := point_second L T m R x hx
      rw [hv] at hlt ⊢
      have h := K.seed_second x₀ hs hlt
      change coefficient K.seed R.r₂ (R.R.second x₀) + _ = _ / _ + (K.seedRegular 1 _ + _)
      rw [h, add_assoc]
      rfl)

/-! ### The first-kind seeds -/

/-- Regular parts of Codex's form `a` at the lifted reserved charts. -/
def srForm (a : L.ι ⊕ Unit) (i : Fin 2) (z : ℂ) : ℂ :=
  coefficient (T.base.N.form L.hcharts L.hfirst L.hsecond m a) (Sum.inl (rB L R i)) z

theorem srForm_holo (a : L.ι ⊕ Unit) (i : Fin 2) :
    DifferentiableOn ℂ (srForm L T m R a i) (Metric.closedBall 0 1) := by
  apply (coefficient_holomorphic (T.base.N.form L.hcharts L.hfirst L.hsecond m a)
    (Sum.inl (rB L R i))).mono
  fin_cases i
  · exact (secondLevelCharts (stepParam L T m) R).first_disk
  · exact (secondLevelCharts (stepParam L T m) R).second_disk

/-- The first-kind member `a` of the lifted family. -/
def dataForm (a : L.ι ⊕ Unit) : FixedScalarKernelData (secondLevelCharts (stepParam L T m) R)
    (liftAtlas L T m) (Sum.inl R.r₁) (Sum.inl R.r₂) :=
  liftedData L T m R K
    (restrict (T.base.N.form L.hcharts L.hfirst L.hsecond m a)
      (secondLevelCharts (stepParam L T m) R).exterior
      (secondLevelCharts (stepParam L T m) R).exterior_nonempty)
    0 (srForm L T m R a) (srForm_holo L T m R a)
    (fun x _ _ => by
      rw [coefficient_restrict, zero_div, zero_add]
      rfl)
    (fun x _ _ => by
      rw [coefficient_restrict, neg_zero, zero_div, zero_add]
      rfl)

/-- **The lifted kernel family** on the `m`-th fibre, from scalar kernel data `K` of `L` w.r.t.
`R` whose residue is `1 / (2πi)`. -/
def liftedKernels (hres : K.residue = 1 / (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) :
    LiftedKernels L T m R where
  data j := Sum.elim (dataForm L T m R K) (fun _ => data₃ L T m R K) j
  seedResidues j := by
    cases j with
    | inl a => simp [dataForm, liftedData]
    | inr u =>
      cases u
      simpa [data₃, liftedData] using hres
  firstKind a := rfl

end Seeds

end ArithCoh.Jorgenson.Degeneration.KernelSewing

namespace ArithCoh.Jorgenson.Degeneration.PairTower

/-- **`KernelSewing` holds** (for every `m`, not only eventually). -/
theorem kernelSewing : KernelSewing := by
  intro g d L T R hR
  exact Filter.Eventually.of_forall fun m =>
    ⟨KernelSewing.liftedKernels L T m R (hR.N.data (Sum.inr ()))
      (by
        have h := hR.N.seedResidues (Sum.inr ())
        rw [if_pos rfl] at h
        exact h)⟩

end ArithCoh.Jorgenson.Degeneration.PairTower
