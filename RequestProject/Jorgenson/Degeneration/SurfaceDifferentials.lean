module

public import RequestProject.Jorgenson.Degeneration.ConformalAtlasMetric
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Holomorphic differentials on the shared finite surface atlas

Coefficients satisfy the actual derivative covector law. Banach-valued
coefficients allow the fixed third-kind kernel to be integrated in its pole
parameter by a continuous linear map, producing a genuine scalar differential.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Differentials

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Conformal

universe u v w

variable {M : Type u} [TopologicalSpace M]
variable (S : FiniteHolAtlas M) (E : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Actual holomorphic covector coefficients with values in E. -/
def differentialSpace : Submodule ℂ (S.ι → ℂ → E) where
  carrier := {a | (∀ i, DifferentiableOn ℂ (a i) (S.chart i).target) ∧
    ∀ i j z, z ∈ (transition S.chart i j).source →
      a i z = deriv (transition S.chart i j) z • a j (transition S.chart i j z)}
  zero_mem' := by
    constructor
    · intro i
      exact differentiableOn_const 0
    · intro i j z hz
      simp
  add_mem' := by
    intro a b ha hb
    constructor
    · intro i
      exact (ha.1 i).add (hb.1 i)
    · intro i j z hz
      change a i z + b i z = _ • (a j _ + b j _)
      rw [ha.2 i j z hz, hb.2 i j z hz, smul_add]
  smul_mem' := by
    intro c a ha
    constructor
    · intro i
      exact (ha.1 i).const_smul c
    · intro i j z hz
      change c • a i z = _ • (c • a j _)
      rw [ha.2 i j z hz, smul_comm]

abbrev Differential := ↥(differentialSpace S E)

variable {S E}

def coefficient (ω : Differential S E) (i : S.ι) (z : ℂ) : E := ω.val i z

theorem coefficient_holomorphic (ω : Differential S E) (i : S.ι) :
    DifferentiableOn ℂ (coefficient ω i) (S.chart i).target := ω.property.1 i

theorem coefficient_transform (ω : Differential S E) (i j : S.ι) {z : ℂ}
    (hz : z ∈ (transition S.chart i j).source) :
    coefficient ω i z = deriv (transition S.chart i j) z • coefficient ω j (transition S.chart i j z) :=
  ω.property.2 i j z hz

variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Applying a fixed continuous linear functional to an actual kernel
family gives an actual global holomorphic differential. -/
def map (L : E →L[ℂ] F) (ω : Differential S E) : Differential S F := by
  refine ⟨fun i z => L (coefficient ω i z), ?_, ?_⟩
  · intro i
    exact L.differentiable.comp_differentiableOn (coefficient_holomorphic ω i)
  · intro i j z hz
    change L (coefficient ω i z) = _
    rw [coefficient_transform ω i j hz, map_smul]

/-- The actual chart integral of a differential along a real curve. -/
def period [NormedSpace ℝ E] (ω : Differential S E) (i : S.ι) (γ : ℝ → ℂ) : E :=
  ∫ t in (0 : ℝ)..1, deriv γ t • coefficient ω i (γ t)

theorem period_chart_invariant [NormedSpace ℝ E] (ω : Differential S E) (i j : S.ι)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (transition S.chart i j).source) :
    period ω i γ = period ω j (transition S.chart i j ∘ γ) := by
  apply intervalIntegral.integral_congr
  intro t ht
  have hd := (transition_hasDerivAt S.chart S.holo i j (hmem ht)).scomp t
    ((hγ.differentiable (by norm_num)) t).hasDerivAt
  dsimp only
  rw [hd.deriv, coefficient_transform ω i j (hmem ht), smul_smul]
  rfl

@[simp] theorem coefficient_map (L : E →L[ℂ] F) (ω : Differential S E)
    (i : S.ι) (z : ℂ) : coefficient (map L ω) i z = L (coefficient ω i z) := rfl

/-- A fixed continuous linear integral preserves periods, not only local
holomorphy. In particular a zero-period kernel produces zero-period corrections. -/
theorem period_map [NormedSpace ℝ E] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℂ] F) (ω : Differential S E) (i : S.ι) (γ : ℝ → ℂ)
    (hint : IntervalIntegrable
      (fun t => deriv γ t • coefficient ω i (γ t)) MeasureTheory.volume 0 1) :
    period (map L ω) i γ = L (period ω i γ) := by
  unfold period
  simp_rw [coefficient_map, ← L.map_smul]
  exact L.intervalIntegral_comp_comm hint

theorem period_map_eq_zero [NormedSpace ℝ E] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℂ] F) (ω : Differential S E) (i : S.ι) (γ : ℝ → ℂ)
    (hint : IntervalIntegrable
      (fun t => deriv γ t • coefficient ω i (γ t)) MeasureTheory.volume 0 1)
    (hzero : period ω i γ = 0) : period (map L ω) i γ = 0 := by
  rw [period_map L ω i γ hint, hzero, map_zero]

/-- Integrability is preserved by the same functional used in sewing. -/
theorem periodIntegrable_map [NormedSpace ℝ E] [NormedSpace ℝ F]
    (L : E →L[ℂ] F) (ω : Differential S E) (i : S.ι) (γ : ℝ → ℂ)
    (hint : IntervalIntegrable
      (fun t => deriv γ t • coefficient ω i (γ t)) MeasureTheory.volume 0 1) :
    IntervalIntegrable (fun t => deriv γ t • coefficient (map L ω) i (γ t))
      MeasureTheory.volume 0 1 := by
  simp_rw [coefficient_map, ← L.map_smul]
  exact ⟨L.integrable_comp hint.1, L.integrable_comp hint.2⟩

@[simp] theorem coefficient_add (ω η : Differential S E) (i : S.ι) (z : ℂ) :
    coefficient (ω + η) i z = coefficient ω i z + coefficient η i z := rfl

theorem period_add [NormedSpace ℝ E] (ω η : Differential S E) (i : S.ι) (γ : ℝ → ℂ)
    (hω : IntervalIntegrable (fun t => deriv γ t • coefficient ω i (γ t))
      MeasureTheory.volume 0 1)
    (hη : IntervalIntegrable (fun t => deriv γ t • coefficient η i (γ t))
      MeasureTheory.volume 0 1) : period (ω + η) i γ = period ω i γ + period η i γ := by
  unfold period
  simp_rw [coefficient_add, smul_add]
  exact intervalIntegral.integral_add hω hη

end ArithCoh.Jorgenson.Degeneration.Differentials
