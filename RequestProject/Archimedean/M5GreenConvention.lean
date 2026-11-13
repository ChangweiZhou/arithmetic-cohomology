module
public import RequestProject.Archimedean.M5ArakelovGreen
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Explicit conversion of M5's additive inverse convention. These are
algebraic adapters, not a scalar PDE or canonical-measure identification.
The additive integration representative and multiplicative diagonal
extension are deliberately different. No residual metric is constructed. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Classical
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance m5ConventionPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance m5ConventionPointMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)

/-- Faltings additive log convention: minus the M5 inverse input. -/
def m5FaltingsGreenLog (G : M5ArakelovGreenData C σ hSmooth L)
    (P Q : ComplexRationalPoint C σ) : ℝ := -m5GreenExtend C σ G.green P Q

/-- Jorgenson--Kramer squared-distance convention: twice the inverse input.
Matching an actual JK kernel additionally requires identical PDE and measure
normalizations. This definition asserts only the conversion expression. -/
def m5JKGreenLog (G : M5ArakelovGreenData C σ hSmooth L)
    (P Q : ComplexRationalPoint C σ) : ℝ := 2*m5GreenExtend C σ G.green P Q

/-- Multiplicative Faltings factor with a zero diagonal. -/
def m5MultiplicativeGreen (G : M5ArakelovGreenData C σ hSmooth L)
    (P Q : ComplexRationalPoint C σ) : ℝ :=
  if P ≠ Q then Real.exp (m5FaltingsGreenLog C σ hSmooth L G P Q) else 0

@[simp] theorem m5MultiplicativeGreen_diag (G : M5ArakelovGreenData C σ hSmooth L)
    (P : ComplexRationalPoint C σ) : m5MultiplicativeGreen C σ hSmooth L G P P = 0 := by
  simp [m5MultiplicativeGreen]

theorem m5MultiplicativeGreen_offDiagonal (G : M5ArakelovGreenData C σ hSmooth L)
    (P Q : ComplexRationalPoint C σ) (hPQ : P ≠ Q) :
    m5MultiplicativeGreen C σ hSmooth L G P Q = Real.exp (-G.green ⟨(P,Q),hPQ⟩) := by
  simp [m5MultiplicativeGreen,m5FaltingsGreenLog,m5GreenExtend,hPQ]

theorem m5MultiplicativeGreen_pos (G : M5ArakelovGreenData C σ hSmooth L)
    (P Q : ComplexRationalPoint C σ) (hPQ : P ≠ Q) :
    0 < m5MultiplicativeGreen C σ hSmooth L G P Q := by
  rw [m5MultiplicativeGreen_offDiagonal C σ hSmooth L G P Q hPQ]
  exact Real.exp_pos _

theorem m5GreenConvention_log (G : M5ArakelovGreenData C σ hSmooth L)
    (P Q : ComplexRationalPoint C σ) (hPQ : P ≠ Q) :
    Real.log (m5MultiplicativeGreen C σ hSmooth L G P Q) =
      m5FaltingsGreenLog C σ hSmooth L G P Q := by
  simp [m5MultiplicativeGreen,hPQ,Real.log_exp]

theorem m5GreenConvention_double (G : M5ArakelovGreenData C σ hSmooth L)
    (P Q : ComplexRationalPoint C σ) :
    m5JKGreenLog C σ hSmooth L G P Q = -2*m5FaltingsGreenLog C σ hSmooth L G P Q := by
  unfold m5JKGreenLog m5FaltingsGreenLog
  ring

theorem m5GreenConvention_mean_zero (G : M5ArakelovGreenData C σ hSmooth L)
    (P : ComplexRationalPoint C σ) :
    (∫ Q, m5FaltingsGreenLog C σ hSmooth L G P Q ∂G.vol) = 0 ∧
    (∫ Q, m5JKGreenLog C σ hSmooth L G P Q ∂G.vol) = 0 := by
  constructor
  · simp only [m5FaltingsGreenLog,integral_neg,G.green_mean_zero,neg_zero]
  · simp only [m5JKGreenLog,integral_const_mul,G.green_mean_zero,mul_zero]

/-- Regression: exponentiating the zero additive representative gives one,
not the zero diagonal of the multiplicative Green factor. -/
theorem m5GreenConvention_diagonal_mismatch (G : M5ArakelovGreenData C σ hSmooth L)
    (P : ComplexRationalPoint C σ) :
    Real.exp (m5FaltingsGreenLog C σ hSmooth L G P P) = 1 ∧
    m5MultiplicativeGreen C σ hSmooth L G P P ≠
      Real.exp (m5FaltingsGreenLog C σ hSmooth L G P P) := by
  simp [m5FaltingsGreenLog,m5GreenExtend,m5MultiplicativeGreen]

/-- The inverse-square residual expression, away from the diagonal.
This is algebra only: existence of its limit is a separate theorem. -/
theorem m5GreenConvention_residual (G : M5ArakelovGreenData C σ hSmooth L)
    (P Q : ComplexRationalPoint C σ) (hPQ : P ≠ Q) (d : ℝ) :
    (d/m5MultiplicativeGreen C σ hSmooth L G P Q)^2 =
      Real.exp (m5JKGreenLog C σ hSmooth L G P Q)*d^2 := by
  rw [m5MultiplicativeGreen_offDiagonal C σ hSmooth L G P Q hPQ]
  simp only [m5JKGreenLog,m5GreenExtend,dif_pos hPQ,div_eq_mul_inv,
    Real.exp_neg,inv_inv,mul_pow]
  have he : (Real.exp (G.green ⟨(P,Q),hPQ⟩))^2 =
      Real.exp (2*G.green ⟨(P,Q),hPQ⟩) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring
end ArithCoh.Archimedean
