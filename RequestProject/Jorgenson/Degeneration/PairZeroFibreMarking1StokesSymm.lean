module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AnalyticReduction
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1StokesReciprocity

/-!
# (α′) Period symmetry of the genus-2 fibre from the planar Stokes reciprocity

`PZ1PlanarRealization m`: the two Fay forms `pz1Form m j` of the `m`-th plumbed fibre written as
planar forms (`Stokes.PlanarForm`) whose planar periods `A₁, A₂, B₁, B₂` are Codex's A-cycle
integrals and B-period matrix entries (with one neck path `γ` closing Codex's crossing arc).

**`pz1_periodSymm_of_realization`**: such a realization gives `PZ1PeriodSymm m`
(`Ω₁₂ = Ω₂₁`), by `Stokes.planar_bilinear` applied to `(w₁, w₂)` (the core period of `w₁`
vanishes by the A-normalization).
-/

@[expose] public noncomputable section

open Set Filter Topology Complex

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.FibreMarking

attribute [local instance] pzCS pzMan

/-- The plumbing parameter of the `m`-th member-1 fibre. -/
abbrev pz1τ (m : ℕ) : ℂ := (pzN₁.parameter m).value

/-- **A planar realization of the two Fay forms of the `m`-th fibre**, compatible with Codex's
A-cycles and B-period matrix. -/
structure PZ1PlanarRealization (m : ℕ) where
  form : Unit ⊕ Unit → Stokes.PlanarForm (pz1τ m)
  γ : ℝ → ℂ
  γ_smooth : ContDiff ℝ 1 γ
  γ_zero : γ 0 = 1 / 2
  γ_one : γ 1 = 2 * pz1τ m
  γ_mem : MapsTo γ (Icc 0 1) (Stokes.NA (pz1τ m))
  A1_eq : ∀ j, (form j).A1 = (pz1Acyc m pzU₁).integral (pz1Form m j)
  A2_eq : ∀ j, (form j).A2 = (pz1Acyc m pzU₂).integral (pz1Form m j)
  B1_eq : ∀ j, (form j).B1 = pz1Ω m pzU₁ j
  B2_eq : ∀ j, (form j).B2 γ = pz1Ω m pzU₂ j

theorem pz1_aCycle_form (m : ℕ) (i j : Unit ⊕ Unit) :
    (pz1Acyc m i).integral (pz1Form m j) = if i = j then 1 else 0 := by
  rw [← pz1A_W m i j]
  exact (ArithCoh.Theta.chartChainIntegral_differentialToHolForm _ _ _).symm

/-- **(α′) from a planar realization.** -/
theorem pz1_periodSymm_of_realization (m : ℕ) (R : PZ1PlanarRealization m) :
    PZ1PeriodSymm m := by
  have hτ0 : pz1τ m ≠ 0 := (pzN₁.parameter m).nonzero
  have hτ : ‖pz1τ m‖ < 1 / 16 := (pzN₁.parameter m).small
  have hA : (R.form pzU₁).A2 = 0 := by
    rw [R.A2_eq, pz1_aCycle_form]; simp
  have h := Stokes.planar_bilinear hτ0 hτ (R.form pzU₁) (R.form pzU₂) hA R.γ_smooth R.γ_zero
    R.γ_one R.γ_mem
  rw [R.A1_eq, R.A1_eq, R.B1_eq, R.B1_eq, R.B2_eq, R.A2_eq, pz1_aCycle_form, pz1_aCycle_form,
    pz1_aCycle_form] at h
  simp only [if_true, reduceCtorEq, if_false, one_mul, mul_zero, sub_zero, mul_one] at h
  exact h

/-- **`I₁` from planar realizations** (eventually in `m`), the area identity and lattice
periods. -/
theorem pairZeroSyncFayCore_I₁Prop_of_planar
    (hα : ∀ᶠ m in atTop, Nonempty (PZ1PlanarRealization m))
    (hβ : ∀ᶠ m in atTop, PZ1AreaBasis m) (hγ : ∀ᶠ m in atTop, PZ1LatticePeriods m) :
    pairZeroSyncFayCore.I₁Prop :=
  pairZeroSyncFayCore_I₁Prop_of_fay (hα.mono fun m ⟨R⟩ => pz1_periodSymm_of_realization m R) hβ hγ

end ArithCoh.Jorgenson.Degeneration.PairZero
