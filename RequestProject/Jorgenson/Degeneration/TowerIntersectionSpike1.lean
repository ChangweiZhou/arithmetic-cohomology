module

public import RequestProject.Theta.Surface.LoopAreaAnalytic

/-!
# Spike: the Hodge input from smooth exactness relative to `2 · genus` loops

Design spike for `docs/Jorgenson/TOWER_INTERSECTION_DESIGN.md` (step T4 of the inductive de Rham
route). On a compact connected surface, suppose `γ : κ → ChartLoop S` are `2 · genus S` closed chart
loops such that

  **(S1)** every closed `C^∞` real form whose `γ`-periods all vanish is exact.

Then the Hodge input `HodgeDecompositionExistsSmooth S` holds: every closed `C^∞` real form is
`Re (f dz) + dφ`. No elliptic theory is used:

* the real period map `f ↦ (Re ∫_{γ x} f)ₓ` is injective on `holForms S`: if its value is `0`,
  `Re (f dz)` is exact by (S1), so all its loop periods vanish and `f = 0`
  (`eq_zero_of_re_loopPeriods`);
* it is therefore bijective (`dim_ℝ holForms S = 2 · genus S = card κ`);
* for a closed `α` take `f` with the `γ`-periods of `α`; `α − Re (f dz)` is exact by (S1).

In the tower this is the step "(S1) on the fibre ⟹ Hodge on the fibre", so the Hodge input
propagates along plumbing once (S1) is glued from the level below.
-/

@[expose] public noncomputable section

open Set Complex

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerIntersectionSpike

open ArithCoh.Theta ArithCoh.Jorgenson.Surface

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-- **(S1) relative to a family of loops**: every closed `C^∞` real form with vanishing periods on
the loops `γ` is exact (with a chart-differentiable primitive). -/
def SmoothExactRel {κ : Type} (S : FiniteHolAtlas M) (γ : κ → ChartLoop S) : Prop :=
  ∀ α : SmoothRealForm S, α.IsClosedForm → (∀ x, α.chainPeriod (γ x).chain = 0) →
    ∃ φ : M → ℝ, ∀ i, ∀ z ∈ (S.chart i).target,
      HasFDerivAt (φ ∘ (S.chart i).symm) (α.coeff i z) z

/-- The real period map of the loops `γ`. -/
def rePeriodMap {κ : Type} (γ : κ → ChartLoop S) : holForms S →ₗ[ℝ] (κ → ℝ) :=
  LinearMap.pi fun x => Complex.reLm.comp ((chainIntegral S (γ x)).restrictScalars ℝ)

theorem rePeriodMap_apply {κ : Type} (γ : κ → ChartLoop S) (f : holForms S) (x : κ) :
    rePeriodMap γ f x = (chainIntegral S (γ x) f).re := rfl

/-- The periods of `Re (f dz)` (as a `C^∞` form) are the real parts of the periods of `f`. -/
theorem chainPeriod_realPartForm_toSmooth (f : holForms S) (δ : ChartLoop S) :
    (realPartForm f).toSmooth.chainPeriod δ.chain = (chainIntegral S δ f).re := by
  rw [RealForm.chainPeriod_toSmooth, chainPeriod_realPartForm]
  rfl

variable [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]

/-- **Injectivity of the real period map under (S1).** -/
theorem rePeriodMap_injective {κ : Type} (γ : κ → ChartLoop S) (hS1 : SmoothExactRel S γ) :
    Function.Injective (rePeriodMap γ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have hz : ∀ x, (realPartForm f).toSmooth.chainPeriod (γ x).chain = 0 := fun x => by
    rw [chainPeriod_realPartForm_toSmooth]
    exact congrFun hf x
  obtain ⟨φ, hφ⟩ := hS1 _ (RealForm.isClosedForm_toSmooth (realPartForm_isClosedForm f)) hz
  refine eq_zero_of_re_loopPeriods f fun δ => ?_
  have h := sum_period_sub_re_chainIntegral_eq_zero (realPartForm f).coeff
    (fun i => ((realPartForm f).smooth i).continuousOn) 0 φ (fun i z hz => by
      have : ((0 : holForms S) : S.ι → ℂ → ℂ) i z = 0 := rfl
      rw [this, map_zero, sub_zero]
      exact hφ i z hz) δ
  have h0 : (chainIntegral S δ (0 : holForms S)).re = 0 := by simp
  rw [h0, sub_zero] at h
  rw [← chainPeriod_realPartForm_toSmooth]
  exact h

/-- **Surjectivity**, from `dim_ℝ holForms S = 2 · genus S = card κ`. -/
theorem rePeriodMap_surjective {κ : Type} [Fintype κ] (γ : κ → ChartLoop S)
    (hS1 : SmoothExactRel S γ) (hcard : Fintype.card κ = 2 * genus S) :
    Function.Surjective (rePeriodMap γ) := by
  haveI := holForms_finiteDimensional S
  have hdim : Module.finrank ℝ (holForms S) = Module.finrank ℝ (κ → ℝ) := by
    rw [finrank_real_of_complex, Module.finrank_fintype_fun_eq_card, hcard]
    rfl
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1
    (rePeriodMap_injective γ hS1)

/-- **The Hodge input from (S1) relative to `2 · genus S` loops** (no elliptic theory). -/
theorem hodgeDecompositionExistsSmooth_of_smoothExactRel {κ : Type} [Fintype κ]
    (γ : κ → ChartLoop S) (hS1 : SmoothExactRel S γ) (hcard : Fintype.card κ = 2 * genus S) :
    HodgeDecompositionExistsSmooth S := by
  intro α hα
  obtain ⟨f, hf⟩ := rePeriodMap_surjective γ hS1 hcard fun x => α.chainPeriod (γ x).chain
  let β : SmoothRealForm S :=
    SmoothRealForm.comb α (fun _ : Fin 1 => 1) (fun _ => (realPartForm f).toSmooth)
  have hβc : β.IsClosedForm :=
    SmoothRealForm.comb_isClosedForm hα _
      fun _ => RealForm.isClosedForm_toSmooth (realPartForm_isClosedForm f)
  have hβp : ∀ x, β.chainPeriod (γ x).chain = 0 := fun x => by
    rw [SmoothRealForm.chainPeriod_comb, Fin.sum_univ_one, one_mul,
      chainPeriod_realPartForm_toSmooth, ← rePeriodMap_apply, hf, sub_self]
  obtain ⟨φ, hφ⟩ := hS1 β hβc hβp
  refine ⟨f, φ, fun i z hz => ?_⟩
  have h := hφ i z hz
  have hc : β.coeff i z = α.coeff i z - reMulCLM (f.1 i z) := by
    rw [SmoothRealForm.comb_coeff, Fin.sum_univ_one, one_smul]
    rfl
  rwa [hc] at h

end ArithCoh.Jorgenson.Degeneration.TowerIntersectionSpike
