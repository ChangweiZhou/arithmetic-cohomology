module

public import RequestProject.Jorgenson.Surface.HolAtlasSurface
public import RequestProject.Jorgenson.Degeneration.SurfaceChartChains
public import Mathlib.LinearAlgebra.StdBasis

/-! # Actual cycle periods as linear maps

The maps are the proved parameter integrals of holomorphic covectors along
actual smooth chart chains. A family with identity period matrix is therefore
linearly independent in the actual global differential space.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Differentials

open ArithCoh.Jorgenson.Surface

universe u v
variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

theorem period_smul (c : ℂ) (ω : Differential S ℂ) (i : S.ι) (γ : ℝ → ℂ) :
    period (c • ω) i γ = c * period ω i γ := by
  unfold period
  change (∫ t in (0 : ℝ)..1, deriv γ t * (c * coefficient ω i (γ t))) =
    c * (∫ t in (0 : ℝ)..1, deriv γ t * coefficient ω i (γ t))
  have he (t : ℝ) : deriv γ t * (c * coefficient ω i (γ t)) =
      c * (deriv γ t * coefficient ω i (γ t)) := mul_left_comm _ _ _
  simp_rw [he]
  exact intervalIntegral.integral_const_mul c _

theorem ChartChain.integral_smul {n : ℕ} (C : ChartChain S n) (c : ℂ) (ω : Differential S ℂ) :
    C.integral (c • ω) = c * C.integral ω := by
  unfold ChartChain.integral
  simp_rw [period_smul]
  exact (Finset.mul_sum _ _ _).symm

def ChartChain.integralLinearMap {n : ℕ} (C : ChartChain S n) : Differential S ℂ →ₗ[ℂ] ℂ where
  toFun := C.integral
  map_add' ω η := C.integral_add ω η
  map_smul' c ω := C.integral_smul c ω

def periodVector {J : Type v} (m : J → ℕ) (A : ∀ j, ChartChain S (m j)) :
    Differential S ℂ →ₗ[ℂ] (J → ℂ) where
  toFun ω j := (A j).integral ω
  map_add' ω η := funext (fun j => (A j).integral_add ω η)
  map_smul' c ω := funext (fun j => (A j).integral_smul c ω)

theorem linearIndependent_of_normalized_periods {J : Type v} [DecidableEq J]
    (m : J → ℕ) (A : ∀ j, ChartChain S (m j)) (ω : J → Differential S ℂ)
    (hnorm : ∀ a j, (A a).integral (ω j) = if a = j then 1 else 0) :
    LinearIndependent ℂ ω := by
  let P := periodVector m A
  have himage : P ∘ ω = fun j : J => Pi.single j (1 : ℂ) := by
    funext j a
    change (A a).integral (ω j) = (Pi.single j (1 : ℂ) : J → ℂ) a
    rw [hnorm]
    by_cases h : a = j
    · subst a
      simp
    · simp [h]
  apply LinearIndependent.of_comp P
  rw [himage]
  exact Pi.linearIndependent_single_one J ℂ

end ArithCoh.Jorgenson.Degeneration.Differentials
