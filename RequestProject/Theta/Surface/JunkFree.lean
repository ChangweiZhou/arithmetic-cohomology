module

public import RequestProject.Theta.Core.Marking

/-!
# Junk-free forms and chart invariance of periods (milestone T3)

* `junkDifferentials S`: Jorgenson's differentials whose coefficients vanish on every chart
  target, i.e. the kernel of `differentialToHolForm`;
* `mem_junkDifferentials_iff`;
* `holFormsEquivQuotient : (Differential S ℂ ⧸ junkDifferentials S) ≃ₗ[ℂ] holForms S`, the
  junk-free identification of T3;
* `period_holForm_chart_invariant`: the period of a holomorphic form along a segment does not
  depend on the chart it is computed in (Jorgenson's `period_chart_invariant`), so
  `chartChainIntegral` is well defined on surface paths.
-/

@[expose] public noncomputable section

open Set

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

universe u

variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)

/-- Differentials vanishing on all chart targets: the junk of `differentialSpace`. -/
def junkDifferentials : Submodule ℂ (Differential S ℂ) :=
  LinearMap.ker (differentialToHolForm S)

theorem mem_junkDifferentials_iff (w : Differential S ℂ) :
    w ∈ junkDifferentials S ↔ ∀ i z, z ∈ (S.chart i).target → coefficient w i z = 0 := by
  classical
  rw [junkDifferentials, LinearMap.mem_ker]
  constructor
  · intro h i z hz
    have := congrArg (fun f : holForms S => f.1 i z) h
    simpa [differentialToHolForm_apply_of_mem S w hz] using this
  · intro h
    ext i z
    by_cases hz : z ∈ (S.chart i).target
    · rw [differentialToHolForm_apply_of_mem S w hz, h i z hz]; rfl
    · simp [differentialToHolForm, hz]

theorem differentialToHolForm_surjective : Function.Surjective (differentialToHolForm S) :=
  fun w => ⟨holFormToDifferential S w, differentialToHolForm_holFormToDifferential S w⟩

/-- **Junk-free identification**: `holForms S ≃ Differential S ℂ ⧸ junk`. -/
def holFormsEquivQuotient : (Differential S ℂ ⧸ junkDifferentials S) ≃ₗ[ℂ] holForms S :=
  (differentialToHolForm S).quotKerEquivOfSurjective (differentialToHolForm_surjective S)

theorem holFormsEquivQuotient_mk (w : Differential S ℂ) :
    holFormsEquivQuotient S (Submodule.Quotient.mk w) = differentialToHolForm S w := rfl

/-- The period of a holomorphic form along a segment is independent of the chart. -/
theorem period_holForm_chart_invariant (f : holForms S) (i j : S.ι) (γ : ℝ → ℂ)
    (hγ : ContDiff ℝ 1 γ) (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (transition S.chart i j).source) :
    period (holFormToDifferential S f) i γ =
      period (holFormToDifferential S f) j (transition S.chart i j ∘ γ) :=
  period_chart_invariant _ i j γ hγ hmem

end ArithCoh.Theta
