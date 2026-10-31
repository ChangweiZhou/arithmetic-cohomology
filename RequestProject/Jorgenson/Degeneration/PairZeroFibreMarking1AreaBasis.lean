module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AreaFibre

/-!
# (β′) on the plumbed genus-2 fibre: the entries `(1,1)`, `(1,2)` and the residual `(2,2)`

By `pz1_formInner_planar` the area pairing of the Fay forms is a planar area integral, and by
`Stokes.planar_area` (applicable since the core period `A₂(w₁) = 0`):

* `pz1_area_11`: `⟨w₁, w₁⟩ = (i/2)(conj Ω₁₁ − Ω₁₁)`;
* `pz1_area_12`: `⟨w₁, w₂⟩ = (i/2)(conj Ω₁₂ − Ω₂₁)`;

for every chart partition and every `m`. The remaining entry is isolated as

* `PZ1PlanarArea22 m`: the planar area identity for the second Fay form `w₂` (core period `1`),
  `∫_{ERc} |f₂|² + ∫_{NR} |h₂|² = (i/2)(conj Ω₂₂ − Ω₂₂)`;

**`pz1AreaBasis_of_planar22`**: `PZ1PlanarArea22 m → PZ1AreaBasis m`, and
`pairZeroSyncFayCore_I₁Prop_of_area22_lattice`.
-/

@[expose] public noncomputable section

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.FibreMarking

attribute [local instance] pzCS pzMan

/-- **The planar area identity** for two planar forms on the fibre with parameter `τ` (the
crossing period closed by the neck path `γ`). `Stokes.planar_area` proves it when the core
period of `ω` vanishes (`planarAreaIdentity_of_A2`). -/
def Stokes.PlanarAreaIdentity {τ : ℂ} (ω η : Stokes.PlanarForm τ) (γ : ℝ → ℂ) : Prop :=
  (∫ W in Stokes.ERc, ω.f W * conj (η.f W)) + (∫ z in Stokes.NR τ, ω.h z * conj (η.h z)) =
    (Complex.I / 2) * (ω.A1 * conj η.B1 - ω.B1 * conj η.A1 + ω.A2 * conj (η.B2 γ) -
      ω.B2 γ * conj η.A2)

theorem Stokes.planarAreaIdentity_of_A2 {τ : ℂ} (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1 / 16)
    (ω η : Stokes.PlanarForm τ) (hA : ω.A2 = 0) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hγ0 : γ 0 = 1 / 2) (hγ1 : γ 1 = 2 * τ) (hγm : MapsTo γ (Icc 0 1) (Stokes.NA τ)) :
    Stokes.PlanarAreaIdentity ω η γ := by
  rw [Stokes.PlanarAreaIdentity, Stokes.planar_area hτ0 hτ ω η hA hγ hγ0 hγ1 hγm, hA]
  ring

section Entries

variable (m : ℕ)

/-- The area pairing of `w₁` with `w_k` by the planar area identity. -/
theorem pz1_area_first (Pt : ArithCoh.Theta.ChartPartition (pz1Fib m)) (k : Unit ⊕ Unit) :
    ArithCoh.Theta.formInner _ Pt (pz1W m pzU₁) (pz1W m k) =
      (Complex.I / 2) * (conj (pz1Ω m pzU₁ k) - pz1Ω m pzU₁ pzU₁ * (if pzU₁ = k then 1 else 0) -
        pz1Ω m pzU₂ pzU₁ * (if pzU₂ = k then 1 else 0)) := by
  set R := pz1Realization m
  have hτ0 : pz1τ m ≠ 0 := (pzN₁.parameter m).nonzero
  have hτ : ‖pz1τ m‖ < 1 / 16 := (pzN₁.parameter m).small
  have hA : (R.form pzU₁).A2 = 0 := by rw [R.A2_eq, pz1_aCycle_form]; simp
  have h := Stokes.planar_area hτ0 hτ (R.form pzU₁) (R.form k) hA R.γ_smooth R.γ_zero R.γ_one
    R.γ_mem
  rw [R.A1_eq, R.A1_eq, R.B1_eq, R.B1_eq, R.B2_eq, R.A2_eq, pz1_aCycle_form, pz1_aCycle_form,
    pz1_aCycle_form] at h
  rw [pz1_formInner_planar m Pt pzU₁ k]
  change (∫ W in Stokes.ERc, (R.form pzU₁).f W * conj ((R.form k).f W)) +
    (∫ z in Stokes.NR (pz1τ m), (R.form pzU₁).h z * conj ((R.form k).h z)) = _
  rw [h]
  rcases k with ⟨⟩ | ⟨⟩ <;> simp

/-- **(β′), entry `(1,1)`**: `⟨w₁, w₁⟩ = (i/2)(conj Ω₁₁ − Ω₁₁)`, for every chart partition. -/
theorem pz1_area_11 (Pt : ArithCoh.Theta.ChartPartition (pz1Fib m)) :
    ArithCoh.Theta.formInner _ Pt (pz1W m pzU₁) (pz1W m pzU₁) =
      (Complex.I / 2) * (conj (pz1Ω m pzU₁ pzU₁) - pz1Ω m pzU₁ pzU₁) := by
  rw [pz1_area_first]; simp

/-- **(β′), entry `(1,2)`**: `⟨w₁, w₂⟩ = (i/2)(conj Ω₁₂ − Ω₂₁)`, for every chart partition. -/
theorem pz1_area_12 (Pt : ArithCoh.Theta.ChartPartition (pz1Fib m)) :
    ArithCoh.Theta.formInner _ Pt (pz1W m pzU₁) (pz1W m pzU₂) =
      (Complex.I / 2) * (conj (pz1Ω m pzU₁ pzU₂) - pz1Ω m pzU₂ pzU₁) := by
  rw [pz1_area_first]; simp

/-- **The residual of (β′)**: the planar area identity for the second Fay form (whose core
period is `1`, so that its primitive is multivalued around the holes). -/
def PZ1PlanarArea22 : Prop :=
  (∫ W in Stokes.ERc, (toPlanar (pz1Form m pzU₂)).f W * conj ((toPlanar (pz1Form m pzU₂)).f W)) +
      (∫ z in Stokes.NR (pz1τ m),
        (toPlanar (pz1Form m pzU₂)).h z * conj ((toPlanar (pz1Form m pzU₂)).h z)) =
    (Complex.I / 2) * (conj (pz1Ω m pzU₂ pzU₂) - pz1Ω m pzU₂ pzU₂)

/-- The residual is exactly the `(2,2)` entry of (β′), for any (equivalently every) chart
partition. -/
theorem pz1_area_22_iff (Pt : ArithCoh.Theta.ChartPartition (pz1Fib m)) :
    ArithCoh.Theta.formInner _ Pt (pz1W m pzU₂) (pz1W m pzU₂) =
        (Complex.I / 2) * (conj (pz1Ω m pzU₂ pzU₂) - pz1Ω m pzU₂ pzU₂) ↔ PZ1PlanarArea22 m := by
  rw [pz1_formInner_planar m Pt pzU₂ pzU₂, PZ1PlanarArea22]

/-- The residual is the planar area identity for the pair `(w₂, w₂)` (the case of a nonzero
core period, `A₂(w₂) = 1`). -/
theorem pz1PlanarArea22_of_identity
    (h : Stokes.PlanarAreaIdentity ((pz1Realization m).form pzU₂) ((pz1Realization m).form pzU₂)
      (pz1Realization m).γ) : PZ1PlanarArea22 m := by
  set R := pz1Realization m
  rw [Stokes.PlanarAreaIdentity, R.A1_eq, R.B1_eq, R.B2_eq, R.A2_eq, pz1_aCycle_form,
    pz1_aCycle_form] at h
  rw [PZ1PlanarArea22]
  change (∫ W in Stokes.ERc, (R.form pzU₂).f W * conj ((R.form pzU₂).f W)) +
    (∫ z in Stokes.NR (pz1τ m), (R.form pzU₂).h z * conj ((R.form pzU₂).h z)) = _
  rw [h]
  simp

/-- **(β′) from the `(2,2)` planar area identity.** -/
theorem pz1AreaBasis_of_planar22 (h : PZ1PlanarArea22 m) : PZ1AreaBasis m := fun Pt =>
  pz1_area_of_three m Pt (pz1_area_11 m Pt) (pz1_area_12 m Pt) ((pz1_area_22_iff m Pt).mpr h) Pt

end Entries

/-- **`I₁` from the `(2,2)` planar area identity and lattice periods** (each eventually in `m`). -/
theorem pairZeroSyncFayCore_I₁Prop_of_area22_lattice (h22 : ∀ᶠ m in atTop, PZ1PlanarArea22 m)
    (hγ : ∀ᶠ m in atTop, PZ1LatticePeriods m) : pairZeroSyncFayCore.I₁Prop :=
  pairZeroSyncFayCore_I₁Prop_of_area_lattice (h22.mono fun m h => pz1AreaBasis_of_planar22 m h) hγ

end ArithCoh.Jorgenson.Degeneration.PairZero
