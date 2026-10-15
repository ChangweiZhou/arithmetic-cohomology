import RequestProject.Parshin.IntrinsicDescent.IntrinsicFieldCost
import RequestProject.Parshin.IntrinsicDescent.CoefficientSupport
import RequestProject.Parshin.AbsoluteBudgetCorestriction.Application
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.IntrinsicDescent.Application
open ArithCoh.Parshin.AbsoluteBudgetCorestriction

theorem intrinsic_absolute_gate (F : Type*) [Field F] [NumberField F]
    (W h D delta c H ell eh eD ed C3 O2unit E K : ℝ)
    (hN : 12*h=W+D+delta-c) (hh : h=H/3+eh)
    (hD : D=(3/4)*H-ell/24+eD) (hd : delta=ell/9+ed)
    (herror : 12*eh-4*eD-4*ed+c ≤ E)
    (hcost : (2/3)*C3+O2unit/24 ≤ Tower.normalizedDiscriminant F)
    (happrox : 2*H-K ≤ ell) :
    Budget.score (W-3*(D+delta)) (Tower.normalizedDiscriminant F) ≤
      (4/9)*H-2*C3-O2unit/8+(E+(5/18)*K) :=
  ArithCoh.Parshin.AbsoluteBudgetCorestriction.Application.absolute_admission
    W h D delta c H ell eh eD ed C3 O2unit _ E K hN hh hD hd herror hcost happrox

/-- Replacing O2 by O2unit loses at most the explicit fixed logarithm. The
65/81 leading threshold therefore survives for arbitrary stable forms. -/
theorem squarepart_necessary (S H C3 O2 O2unit A2 E eB fixed : ℝ)
    (hS : 0 ≤ S) (hgate : S ≤ (4/9)*H-2*C3-O2unit/8+E)
    (hloss : O2-O2unit ≤ fixed) (hsize : 18*H-2*A2-eB ≤ O2) :
    (65/9)*H+8*C3-4*(E+(eB+fixed)/8) ≤ A2 := by
  apply ArithCoh.Parshin.AbsoluteBudgetCorestriction.Application.squarepart_admission S H C3 O2unit A2 E (eB+fixed) hS hgate
  linarith
end ArithCoh.Parshin.IntrinsicDescent.Application
