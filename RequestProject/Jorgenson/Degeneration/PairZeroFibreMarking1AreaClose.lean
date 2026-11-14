module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AreaSlitFinal
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AreaBasis
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1LatticeFibre

/-!
# Closing (β′) and `I₁` for member 1 of the (2,1) pair

* `pz1τ_real`: the plumbing parameter of the `m`-th fibre is the real number `1/(n+1)`;
* `pz1γ_real`: Codex's neck path `neckCrossing τ (1/2)` is then real;
* `pz1PlanarArea22 m`: the residual `(2,2)` planar area identity, from `Stokes.planar_area_self`;
* **`pz1_areaBasis m : PZ1AreaBasis m`** for every `m`;
* **`pairZeroSyncFayCore_I₁Prop_holds : pairZeroSyncFayCore.I₁Prop`**, unconditionally (with
  `pz1_latticePeriods`).
-/

@[expose] public noncomputable section

open Set Filter Topology Complex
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

/-- The planar area identity for a real positive parameter given as an equation. -/
theorem Stokes.planarAreaIdentity_self_of_real {τ : ℂ} {s : ℝ} (hτs : τ = (s : ℂ)) (hs : 0 < s)
    (hs16 : s < 1 / 16) (ω : Stokes.PlanarForm τ) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hγ0 : γ 0 = 1 / 2) (hγ1 : γ 1 = 2 * τ) (hγm : MapsTo γ (Icc 0 1) (Stokes.NA τ))
    (hγr : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).im = 0) : Stokes.PlanarAreaIdentity ω ω γ := by
  subst hτs
  exact Stokes.planar_area_self hs hs16 ω hγ hγ0 hγ1 hγm hγr

/-- The plumbing parameter of the `m`-th member-1 fibre is real and positive. -/
theorem pz1τ_real (m : ℕ) : ∃ s : ℝ, 0 < s ∧ s < 1 / 16 ∧ pz1τ m = (s : ℂ) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, pz1τ m = parameterValue n := ⟨_, nseed_parameter_value pzN₁ m⟩
  refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_, by rw [hn, parameterValue]; push_cast; ring⟩
  have h := (pzN₁.parameter m).small
  change ‖pz1τ m‖ < 1 / 16 at h
  rw [hn, parameterValue] at h
  have : ‖(1 : ℂ) / ((n : ℂ) + 1)‖ = 1 / ((n : ℝ) + 1) := by
    rw [norm_div, norm_one]
    congr 1
    rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rwa [this] at h

/-- Codex's neck path is real for a real positive parameter. -/
theorem pz1γ_real (m : ℕ) {s : ℝ} (hs : 0 < s) (hτs : pz1τ m = (s : ℂ)) (t : ℝ) :
    (pz1γ m t).im = 0 := by
  have hl : Complex.log (pzN₁.parameter m).value = ((Real.log s : ℝ) : ℂ) := by
    change Complex.log (pz1τ m) = _
    rw [hτs, ← Complex.ofReal_log hs.le]
  have he : crossingExponent (pzN₁.parameter m) (1 / 2) t =
      ((Real.log (1 / 2) + t * (Real.log s - 2 * Real.log (1 / 2)) : ℝ) : ℂ) := by
    simp only [crossingExponent, crossingLog, hl]
    push_cast
    ring
  change (Complex.exp (crossingExponent (pzN₁.parameter m) (1 / 2) t)).im = 0
  rw [he]
  exact Complex.exp_ofReal_im _

/-- **The residual `(2,2)` planar area identity holds for every `m`.** -/
theorem pz1PlanarArea22 (m : ℕ) : PZ1PlanarArea22 m := by
  obtain ⟨s, hs, hs16, hτs⟩ := pz1τ_real m
  set R := pz1Realization m
  exact pz1PlanarArea22_of_identity m
    (Stokes.planarAreaIdentity_self_of_real hτs hs hs16 (R.form pzU₂) R.γ_smooth R.γ_zero R.γ_one
      R.γ_mem (fun t _ => pz1γ_real m hs hτs t))

/-- **(β′) The area identity on the Fay basis**, for every `m`. -/
theorem pz1_areaBasis (m : ℕ) : PZ1AreaBasis m := pz1AreaBasis_of_planar22 m (pz1PlanarArea22 m)

/-- **`I₁` for the synchronized Fay core of the (2,1) pair.** -/
theorem pairZeroSyncFayCore_I₁Prop_holds : pairZeroSyncFayCore.I₁Prop :=
  pairZeroSyncFayCore_I₁Prop_of_area_lattice (Eventually.of_forall pz1_areaBasis)
    (Eventually.of_forall pz1_latticePeriods)

end ArithCoh.Jorgenson.Degeneration.PairZero
