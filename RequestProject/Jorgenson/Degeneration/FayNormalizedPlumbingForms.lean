module

public import RequestProject.Jorgenson.Degeneration.FayNormalizedSeedCollection
public import RequestProject.Jorgenson.Degeneration.SurfaceDifferentialClasses

/-! # A-normalized, geometrically independent plumbing forms

Normalization is proved from fixed scalar seed/kernel periods and the actual
core integral. The resulting geometric one-form classes are linearly independent.
Spanning, genus, and homological symplectic-basis identification are not assumed
or asserted by this construction.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Fay.NormalizedSeedCollection

open ArithCoh.Jorgenson.Surface Differentials Plumbing Conformal

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}

theorem old_a_period (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (n : ℕ) (a : ι) (j : ι ⊕ Unit) :
    (N.aCycles hcharts hfirst hsecond n (Sum.inl a)).integral (N.form hcharts hfirst hsecond n j) =
      if (Sum.inl a : ι ⊕ Unit) = j then 1 else 0 := by
  have h := (N.data j).global_chain_normalization hcharts hfirst hsecond (N.parameter n)
    (sequenceParameter_valid N.fixed j n).1 (sequenceParameter_valid N.fixed j n).2
    (N.oldA a) (fun k w => N.kernelAPeriods a j k w)
  exact h.trans (N.seedAPeriods a j)

theorem core_a_period (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (n : ℕ) (j : ι ⊕ Unit) :
    (N.aCycles hcharts hfirst hsecond n (Sum.inr ())).integral (N.form hcharts hfirst hsecond n j) =
      if (Sum.inr () : ι ⊕ Unit) = j then 1 else 0 := by
  change (coreChartChain B (N.parameter n) S hcharts hfirst hsecond).integral
    (N.form hcharts hfirst hsecond n j) = _
  rw [coreChartChain_integral]
  change period (differentialSequence N.fixed N.first_chart N.second_chart hcharts hfirst hsecond j n)
    (Sum.inr ()) (corePoint (sequenceParameter N.fixed n)) = _
  rw [differentialSequence_core_period]
  change (N.data j).residue * (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = _
  rw [N.seedResidues j]
  have hc : (((2 * Real.pi : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)) Complex.I_ne_zero
  by_cases h : j = Sum.inr ()
  · subst j
    exact div_mul_cancel₀ 1 hc
  · simp only [if_neg h, zero_mul, if_neg (Ne.symm h)]

/-- The identity A-period matrix is derived on the actual closed cycles
of the actual plumbing fibers, for every common sequence parameter. -/
theorem a_periods (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (n : ℕ) (a j : ι ⊕ Unit) :
    (N.aCycles hcharts hfirst hsecond n a).integral (N.form hcharts hfirst hsecond n j) =
      if a = j then 1 else 0 := by
  cases a with
  | inl a => exact N.old_a_period hcharts hfirst hsecond n a j
  | inr a => cases a; exact N.core_a_period hcharts hfirst hsecond n j

def geometricForm (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (n : ℕ) (j : ι ⊕ Unit) :
    DifferentialClass (plumbingDifferentialAtlas B (N.parameter n) S hcharts hfirst hsecond) :=
  classOf _ (N.form hcharts hfirst hsecond n j)

theorem geometricForms_linearIndependent (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (n : ℕ) :
    LinearIndependent ℂ (N.geometricForm hcharts hfirst hsecond n) :=
  linearIndependent_classes_of_normalized (aCycleSegments N.oldSegments)
    (N.aCycles hcharts hfirst hsecond n) (N.form hcharts hfirst hsecond n)
    (N.a_periods hcharts hfirst hsecond n)

end ArithCoh.Jorgenson.Degeneration.Fay.NormalizedSeedCollection
