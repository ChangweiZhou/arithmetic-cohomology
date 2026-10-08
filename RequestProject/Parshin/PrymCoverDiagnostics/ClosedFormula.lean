module
public import RequestProject.Parshin.PrymCoverDiagnostics.TripodCertificate
set_option autoImplicit false
set_option maxHeartbeats 8000000
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.PrymCoverDiagnostics

/-! Explicit expressions derived on paper from the finite character Green
kernel. Their algebraic reduction and sign are formalized below. The
identification with the actual 112-vertex resistance/theta/tau sums remains
separate from these algebraic certificates and is not silently assumed. -/

def tripodF0 (a b c : ℝ) : ℝ :=
  3*(a+b+c)+9*(a*b/(a+b)+a*c/(a+c)+b*c/(b+c))+27*a*b*c/(a*b+a*c+b*c)

def tripodFa (a b c : ℝ) : ℝ := 15*a+3*b+3*c+9*b*c/(b+c)

def tripodEdgeResistanceExpression (a b c : ℝ) : ℝ :=
  (31*a+tripodF0 a b c-tripodFa a b c)/64

def tripodClosedTau (a b c : ℝ) : ℝ :=
  ((a+tripodFa a b c-tripodF0 a b c)^2/a+
    (b+tripodFa b a c-tripodF0 a b c)^2/b+
    (c+tripodFa c a b-tripodF0 a b c)^2/c)/256+tripodF0 a b c/64+
  (16/3)*((a-tripodEdgeResistanceExpression a b c)^2/a+
    (b-tripodEdgeResistanceExpression b a c)^2/b+
    (c-tripodEdgeResistanceExpression c a b)^2/c)

def tripodClosedTheta (a b c : ℝ) : ℝ :=
  384*(a+b+c)+512*(tripodF0 a b c+tripodFa a b c+tripodFa b a c+tripodFa c a b)

def tripodClosedEpsilon (a b c : ℝ) : ℝ :=
  (512/129)*tripodClosedTau a b c+tripodClosedTheta a b c/258

def tripodClosedDefect (a b c : ℝ) : ℝ := tripodClosedEpsilon a b c-(320/3)*(a+b+c)

/-- Exact reduction of the Fourier expressions; not a geometric input equality. -/
theorem tripod_closed_defect_eq_rational {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    tripodClosedDefect a b c = tripodRationalDefect a b c := by
  have hab : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  have hac : a+c ≠ 0 := ne_of_gt (add_pos ha hc)
  have hbc : b+c ≠ 0 := ne_of_gt (add_pos hb hc)
  have hp : a*b+a*c+b*c ≠ 0 := by positivity
  have hba : b+a ≠ 0 := by linarith
  have hca : c+a ≠ 0 := by linarith
  have hcb : c+b ≠ 0 := by linarith
  have hbp : b*a+b*c+a*c ≠ 0 := by positivity
  have hcp : c*a+c*b+a*b ≠ 0 := by positivity
  unfold tripodClosedDefect tripodClosedEpsilon tripodClosedTau tripodClosedTheta
    tripodEdgeResistanceExpression tripodF0 tripodFa tripodRationalDefect
    tripodPolynomial tripodM42 tripodM411 tripodM33 tripodM321 tripodDenominator
  field_simp [ha.ne',hb.ne',hc.ne',hab,hac,hbc,hba,hca,hcb,hp,hbp,hcp]
  ring

theorem tripod_closed_defect_upper {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    tripodClosedDefect a b c ≤ -(1244/43)*(a+b+c) := by
  rw [tripod_closed_defect_eq_rational ha hb hc]
  exact tripod_rational_defect_upper ha hb hc

theorem tripod_closed_equal_lengths {ell : ℝ} (hell : ell ≠ 0) :
    tripodClosedTau ell ell ell = (465/128)*ell ∧
    tripodClosedTheta ell ell ell = 56448*ell ∧
    tripodClosedEpsilon ell ell ell = (10028/43)*ell := by
  unfold tripodClosedEpsilon tripodClosedTheta tripodClosedTau
    tripodEdgeResistanceExpression tripodF0 tripodFa
  field_simp
  constructor
  · ring
  constructor <;> ring

end ArithCoh.Parshin.PrymCoverDiagnostics
