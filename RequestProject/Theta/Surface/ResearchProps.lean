module

public import RequestProject.Theta.Surface.AbelJacobiSmooth
public import RequestProject.Theta.Analytic.ThetaDivisor
public import Mathlib.Analysis.Analytic.Order

/-!
# The two research-scale steps H5 and "degree g", as named Props

* `RealForm S`: smooth real 1-forms on the atlas, i.e. covectors `αᵢ(z) : ℂ →L[ℝ] ℝ` that transform by
  the chart transitions; `RealForm.IsClosedForm` (`dα = 0`, symmetric derivative); periods along chart
  chains (`RealForm.chainPeriod`).
* **`DeRhamPeriodsExist S m`** (output of step H5): every pair of real period vectors `(u, v)` is
  realised by a closed smooth real 1-form, with `∫_{aᵢ} α = uᵢ` and `∫_{bᵢ} α = vᵢ`. This is de Rham
  surjectivity for the marking. The classical proof uses Poincaré-dual forms on collars of the
  embedded loops.
* **`ThetaPullbackDegree m hN p₀`**: for every `e` such that `θ(AJ(·) − e)` is not identically zero
  on `M`, its zero set is finite and the zero orders sum to `genus S`. The order at `p` is measured
  on holomorphic local lifts `L` of the Abel–Jacobi map in the chart at `p` (`IsAJLift`), and is
  independent of the lift.
-/

@[expose] public noncomputable section

open Set
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

namespace ArithCoh.Theta

universe u w

variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)

/-- A smooth real 1-form on the atlas: chart covectors transforming by the transitions. -/
structure RealForm where
  coeff : S.ι → ℂ → (ℂ →L[ℝ] ℝ)
  smooth : ∀ i, ContDiffOn ℝ ⊤ (coeff i) (S.chart i).target
  cocycle : ∀ i j z, z ∈ (transition S.chart i j).source →
    coeff i z = (coeff j (transition S.chart i j z)).comp
      ((deriv (transition S.chart i j) z) • (1 : ℂ →L[ℝ] ℂ))

variable {S}

/-- `dα = 0`: the chart derivatives of the covectors are symmetric. -/
def RealForm.IsClosedForm (α : RealForm S) : Prop :=
  ∀ i, ∀ z ∈ (S.chart i).target, ∀ v w : ℂ,
    fderiv ℝ (α.coeff i) z v w = fderiv ℝ (α.coeff i) z w v

/-- The integral of `α` along one chart segment. -/
def RealForm.segPeriod (α : RealForm S) (i : S.ι) (γ : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, α.coeff i (γ t) (deriv γ t)

/-- The integral of `α` along a chart chain. -/
def RealForm.chainPeriod (α : RealForm S) {n : ℕ} (C : ChartChain S n) : ℝ :=
  ∑ k, α.segPeriod (C.index k) (C.curve k)

variable (S)
variable {κ : Type w} [Fintype κ] [DecidableEq κ]

/-- **Step H5 (research-scale)**: de Rham surjectivity for the marking. -/
def DeRhamPeriodsExist (m : SymplecticMarking S κ) : Prop :=
  ∀ u v : κ → ℝ, ∃ α : RealForm S, α.IsClosedForm ∧
    ∀ i, α.chainPeriod (m.a i).chain = u i ∧ α.chainPeriod (m.b i).chain = v i

variable {S}

/-- `L` is a holomorphic local lift of the Abel–Jacobi map on `U` in the chart `i`. -/
def IsAJLift [PreconnectedSpace M] (m : SymplecticMarking S κ) (hN : NormalizedBasisExists S m)
    (p₀ : M) (i : S.ι) (U : Set ℂ) (L : ℂ → κ → ℂ) : Prop :=
  IsOpen U ∧ U ⊆ (S.chart i).target ∧ DifferentiableOn ℂ L U ∧
    ∀ z ∈ U, Jac.mk _ (L z) = abelJacobi m hN p₀ ((S.chart i).symm z)

/-- The order of vanishing of `θ(AJ(·) − e)` at `p`, read on holomorphic local lifts in the chosen
chart at `p` (the infimum over lifts; it does not depend on the lift). -/
def thetaPullbackOrder [PreconnectedSpace M] (m : SymplecticMarking S κ)
    (hN : NormalizedBasisExists S m) (p₀ : M) (e : κ → ℂ) (p : M) : ℕ∞ :=
  sInf {n | ∃ U L, IsAJLift m hN p₀ (atlasChartIdx S p) U L ∧
    S.chart (atlasChartIdx S p) p ∈ U ∧
    analyticOrderAt (fun z => riemannTheta (periodMatrix S m) (L z - e))
      (S.chart (atlasChartIdx S p) p) = n}

/-- **Degree `g` of the theta pullback (research-scale).** -/
def ThetaPullbackDegree [PreconnectedSpace M] (m : SymplecticMarking S κ)
    (hN : NormalizedBasisExists S m) (p₀ : M) : Prop :=
  ∀ e : κ → ℂ, (∃ p, abelJacobi m hN p₀ p - Jac.mk _ e ∉ thetaDivisor (periodMatrix S m)) →
    ∃ Z : Finset M,
      (∀ p, p ∈ Z ↔ abelJacobi m hN p₀ p - Jac.mk _ e ∈ thetaDivisor (periodMatrix S m)) ∧
      ∑ p ∈ Z, thetaPullbackOrder m hN p₀ e p = (genus S : ℕ∞)

end ArithCoh.Theta
