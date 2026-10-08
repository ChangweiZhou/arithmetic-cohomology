module
public import RequestProject.Parshin.PrymCoverDiagnostics.TripodCertificate
set_option autoImplicit false
set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.PrymCoverDiagnostics

/-! The closed Fourier expressions for the two-edge elliptic path.
The actual character-mode/kernel assembly is not claimed by these identities.
The all-compact-type geometric classification remains a written result. -/

def chainClosedTau (a b : ℝ) : ℝ := (107*a^2+106*a*b+107*b^2)/(32*(a+b))
def chainClosedTheta (a b : ℝ) : ℝ := 1152*(11*a^2+30*a*b+11*b^2)/(a+b)
def chainClosedEpsilon (a b : ℝ) : ℝ :=
  (512/129)*chainClosedTau a b+chainClosedTheta a b/258

def chainClosedDefect (a b : ℝ) : ℝ := chainClosedEpsilon a b-(320/3)*(a+b)

theorem chain_closed_defect_identity {a b : ℝ} (hab : a+b ≠ 0) :
    chainClosedDefect a b = -(1904/43)*(a+b)+(960/43)*a*b/(a+b) := by
  unfold chainClosedDefect chainClosedEpsilon chainClosedTau chainClosedTheta
  field_simp [hab]
  ring

theorem chain_closed_defect_upper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    chainClosedDefect a b ≤ -(1664/43)*(a+b) := by
  have hab : 0 < a+b := add_pos ha hb
  have hm : a*b/(a+b) ≤ (a+b)/4 := by
    apply (div_le_iff₀ hab).mpr
    nlinarith [sq_nonneg (a-b)]
  rw [chain_closed_defect_identity hab.ne']
  have hs := mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 960/43)
  calc
    -(1904/43)*(a+b)+(960/43)*a*b/(a+b) =
        -(1904/43)*(a+b)+(960/43)*(a*b/(a+b)) := by ring
    _ ≤ -(1904/43)*(a+b)+(960/43)*((a+b)/4) := add_le_add (le_refl _) hs
    _ = -(1664/43)*(a+b) := by ring

theorem chain_closed_defect_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    chainClosedDefect a b < 0 := by
  have h := chain_closed_defect_upper ha hb
  have hn : -(1664/43:ℝ)*(a+b) < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) (add_pos ha hb)
  exact h.trans_lt hn

theorem chain_closed_equal_lengths {ell : ℝ} (hell : ell ≠ 0) :
    chainClosedDefect ell ell = -(3328/43)*ell := by
  have hsum : ell+ell ≠ 0 := by simpa [two_mul] using mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hell
  rw [chain_closed_defect_identity hsum]
  field_simp [hell]
  ring

/-- A common bound for the three *closed formulas*, without asserting the
missing finite-network or stable-curve identifications for every tree. -/
theorem compact_type_closed_formula_bounds {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    -(1904/43)*a ≤ -(1244/43)*a ∧
    chainClosedDefect a b ≤ -(1244/43)*(a+b) ∧
    tripodRationalDefect a b c ≤ -(1244/43)*(a+b+c) := by
  have hchain := chain_closed_defect_upper ha hb
  have htripod := tripod_rational_defect_upper ha hb hc
  constructor
  · nlinarith
  constructor
  · nlinarith
  · exact htripod

end ArithCoh.Parshin.PrymCoverDiagnostics
