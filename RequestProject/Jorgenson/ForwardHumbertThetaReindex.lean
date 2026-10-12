module

public import RequestProject.Jorgenson.ForwardBiellipticPeriodBasis
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic.Ring

/-!
# Humbert genus-two theta: exact even/odd quadratic reindexing

The mathematical formula, for Im B,Im D>0, is
  Theta([[B,-B/2],[-B/2,(B+D)/4]])
    = theta3(B)*theta3(D)+theta2(B)*theta2(D).
The integer-index equivalence and termwise factorizations are proved
as source-level Lean drafts below. Full completed tsum/Fubini proof
and the integral-geometric period-basis comparison remain outstanding.
-/

@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.ForwardHumbert

def adaptedThetaQuadratic (B D : ℂ) (m n : ℤ) : ℂ :=
  B * (m : ℂ) ^ 2 - B * (m : ℂ) * (n : ℂ) +
    adaptedNormalPeriod B D * (n : ℂ) ^ 2

theorem adaptedThetaQuadratic_even (B D : ℂ) (l k : ℤ) :
    adaptedThetaQuadratic B D (l+k) (2*k) =
      B * (l : ℂ) ^ 2 + D * (k : ℂ) ^ 2 := by
  unfold adaptedThetaQuadratic adaptedNormalPeriod
  push_cast
  ring

theorem adaptedThetaQuadratic_odd (B D : ℂ) (l k : ℤ) :
    adaptedThetaQuadratic B D (l+k+1) (2*k+1) =
      B * ((l : ℂ) + 1 / 2) ^ 2 +
        D * ((k : ℂ) + 1 / 2) ^ 2 := by
  unfold adaptedThetaQuadratic adaptedNormalPeriod
  push_cast
  ring

def adaptedThetaTerm (B D : ℂ) (p : ℤ × ℤ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I *
    adaptedThetaQuadratic B D p.1 p.2)

def adaptedTheta (B D : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, adaptedThetaTerm B D p

def oneThetaThreeTerm (Z : ℂ) (n : ℤ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * Z * (n : ℂ) ^ 2)

def oneThetaTwoTerm (Z : ℂ) (n : ℤ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I *
    Z * ((n : ℂ) + 1 / 2) ^ 2)

theorem oneThetaThreeTerm_jacobi (Z : ℂ) (n : ℤ) :
    oneThetaThreeTerm Z n = jacobiTheta₂_term n 0 Z := by
  unfold oneThetaThreeTerm jacobiTheta₂_term
  congr 1
  ring

theorem oneThetaTwoTerm_jacobi (Z : ℂ) (n : ℤ) :
    oneThetaTwoTerm Z n =
      Complex.exp ((Real.pi : ℂ) * Complex.I * Z / 4) *
        jacobiTheta₂_term n (Z / 2) Z := by
  unfold oneThetaTwoTerm jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem adaptedThetaTerm_even (B D : ℂ) (l k : ℤ) :
    adaptedThetaTerm B D (l+k, 2*k) =
      oneThetaThreeTerm B l * oneThetaThreeTerm D k := by
  unfold adaptedThetaTerm oneThetaThreeTerm
  rw [adaptedThetaQuadratic_even, mul_add, Complex.exp_add]
  congr 1 <;> congr 1 <;> ring

theorem adaptedThetaTerm_odd (B D : ℂ) (l k : ℤ) :
    adaptedThetaTerm B D (l+k+1, 2*k+1) =
      oneThetaTwoTerm B l * oneThetaTwoTerm D k := by
  unfold adaptedThetaTerm oneThetaTwoTerm
  rw [adaptedThetaQuadratic_odd, mul_add, Complex.exp_add]
  congr 1 <;> congr 1 <;> ring

end ArithCoh.Jorgenson.ForwardHumbert
