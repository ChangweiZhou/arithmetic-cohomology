module
public import RequestProject.Parshin.CorrectedArakelov.FiniteBudget
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.CorrectedArakelov

/-- Numerical Cinkir formulas; instantiating them with actual graph invariants
requires the published graph comparison theorems. -/
def lambdaValue (tau theta L : ℝ) : ℝ := (12*tau+theta/2+2*L)/28
def epsilonValue (tau theta : ℝ) : ℝ := (8/3)*tau+theta/6
def phiValue (tau theta L : ℝ) : ℝ :=
  21*(lambdaValue tau theta L-(L+epsilonValue tau theta)/12)
def correctionValue (tau theta L : ℝ) : ℝ :=
  epsilonValue tau theta+(4/7)*phiValue tau theta L

theorem regression_normalization (tau theta L : ℝ) :
    correctionValue tau theta L = 12*lambdaValue tau theta L-L ∧
    correctionValue tau theta L = (36/7)*tau+(3/14)*theta-L/7 := by
  unfold correctionValue phiValue epsilonValue lambdaValue
  constructor <;> ring

theorem loop_regression (l : ℝ) :
    lambdaValue (l/12) 0 l = 3*l/28 ∧
    epsilonValue (l/12) 0 = 2*l/9 ∧
    phiValue (l/12) 0 l = l/9 ∧
    correctionValue (l/12) 0 l = 2*l/7 := by
  simp only [correctionValue, phiValue, epsilonValue, lambdaValue]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem bridge_regression (l : ℝ) :
    lambdaValue (l/4) (6*l) l = 2*l/7 ∧
    epsilonValue (l/4) (6*l) = 5*l/3 ∧
    phiValue (l/4) (6*l) l = 4*l/3 ∧
    correctionValue (l/4) (6*l) l = 17*l/7 := by
  simp only [correctionValue, phiValue, epsilonValue, lambdaValue]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem parallel_edge_regression (L r : ℝ) :
    lambdaValue (L/12) (8*r) L = (3*L+4*r)/28 ∧
    epsilonValue (L/12) (8*r) = 2*L/9+4*r/3 ∧
    phiValue (L/12) (8*r) L = L/9+2*r/3 ∧
    correctionValue (L/12) (8*r) L = 2*L/7+12*r/7 := by
  simp only [correctionValue, phiValue, epsilonValue, lambdaValue]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem parallel_edge_upper (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    correctionValue ((a+b)/12) (8*(a*b/(a+b))) (a+b) ≤ (5/7)*(a+b) := by
  have hr := parallel_resistance_bound a b ha hb
  rw [(parallel_edge_regression (a+b) (a*b/(a+b))).2.2.2]
  linarith

end ArithCoh.Parshin.CorrectedArakelov
