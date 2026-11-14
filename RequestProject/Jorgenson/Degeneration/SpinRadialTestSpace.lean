module

public import RequestProject.Jorgenson.Degeneration.SpinRadialOperator
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # Actual smooth radial tests and their Hilbert classes

The radial Hilbert space is complex L² of the real line, as dictated by the
proved spin mass pullback. Tests are genuine compactly supported smooth
functions. Their literal derivatives, L² classes and density are constructed.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Distributions ContDiff Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

abbrev RadialTest := 𝓓((⊤ : Opens ℝ), ℂ)
abbrev RadialL2 := Lp ℂ 2 (volume : Measure ℝ)

/-- The literal real derivative preserves the same actual test space. -/
def testDeriv (f : RadialTest) : RadialTest :=
  ⟨deriv f, (contDiff_infty_iff_deriv.mp f.contDiff).2,
    f.hasCompactSupport.deriv, subset_univ _⟩

@[simp] theorem testDeriv_apply (f : RadialTest) (r : ℝ) : testDeriv f r = deriv f r := rfl

def testDerivLinear : RadialTest →ₗ[ℂ] RadialTest where
  toFun := testDeriv
  map_add' f g := by
    apply TestFunction.ext
    intro r
    exact deriv_add ((contDiff_infty_iff_deriv.mp f.contDiff).1 r)
      ((contDiff_infty_iff_deriv.mp g.contDiff).1 r)
  map_smul' c f := by
    apply TestFunction.ext
    intro r
    exact deriv_const_smul c ((contDiff_infty_iff_deriv.mp f.contDiff).1 r)

theorem test_memLp (f : RadialTest) : MemLp f 2 (volume : Measure ℝ) :=
  f.contDiff.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

def testL2 (f : RadialTest) : RadialL2 := (test_memLp f).toLp f

theorem coeFn_testL2 (f : RadialTest) : (testL2 f : ℝ → ℂ) =ᵐ[volume] f :=
  (test_memLp f).coeFn_toLp

theorem testL2_add (f g : RadialTest) : testL2 (f + g) = testL2 f + testL2 g := by
  apply Lp.ext
  filter_upwards [coeFn_testL2 (f + g), coeFn_testL2 f, coeFn_testL2 g,
    Lp.coeFn_add (testL2 f) (testL2 g)] with r h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]
  rfl

theorem testL2_smul (c : ℂ) (f : RadialTest) : testL2 (c • f) = c • testL2 f := by
  apply Lp.ext
  filter_upwards [coeFn_testL2 (c • f), coeFn_testL2 f, Lp.coeFn_smul c (testL2 f)] with r h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2]
  rfl

def testL2Linear : RadialTest →ₗ[ℂ] RadialL2 where
  toFun := testL2
  map_add' := testL2_add
  map_smul' := testL2_smul

theorem testL2_inner (f g : RadialTest) :
    ⟪testL2 f, testL2 g⟫_ℂ = ∫ r : ℝ, star (f r) * g r := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_testL2 f, coeFn_testL2 g] with r hf hg
  change inner ℂ (testL2 f r) (testL2 g r) = _
  rw [hf, hg]
  simp only [RCLike.inner_apply, Complex.star_def, mul_comm]

theorem denseRange_testL2 : DenseRange testL2 := by
  apply (Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := (volume : Measure ℝ))
    (by norm_num : (2 : ENNReal) ≠ ⊤)).mono
  rintro g ⟨f, hgf, hfc, hfs⟩
  let t : RadialTest := ⟨f, hfs, hfc, subset_univ _⟩
  refine ⟨t, ?_⟩
  apply Lp.ext
  exact (coeFn_testL2 t).trans hgf.symm

theorem radialL2_eq_zero_of_test_inner {v : RadialL2}
    (hv : ∀ t : RadialTest, ⟪v, testL2 t⟫_ℂ = 0) : v = 0 := by
  have he : (fun w : RadialL2 => ⟪v, w⟫_ℂ) = fun _ => (0 : ℂ) :=
    denseRange_testL2.equalizer (by fun_prop) continuous_const (funext hv)
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (congrFun he v)

end ArithCoh.Jorgenson.Degeneration.Spin
