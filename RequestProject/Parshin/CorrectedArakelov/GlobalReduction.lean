module
public import RequestProject.Parshin.CorrectedArakelov.Identities
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CorrectedArakelov

theorem global_corrected_upper (W G phiInf B D0 D1 : ℝ)
    (hW : W = (4/7)*(G+phiInf)+B)
    (hB : B ≤ (13/14)*D0+(17/7)*D1) :
    W ≤ (4/7)*(G+phiInf)+(13/14)*D0+(17/7)*D1 := by linarith

/-- Exact necessary and sufficient signed global gate, retaining the actual B. -/
theorem target_iff_signed_gate (W G phiInf B D0 D1 alpha beta C : ℝ)
    (hW : W = (4/7)*(G+phiInf)+B) :
    W ≤ alpha*D0+beta*D1+C ↔
    (4/7)*(G+phiInf) ≤ alpha*D0+beta*D1-B+C := by
  constructor <;> intro h <;> linarith

/-- The coarse finite ledger gives a sufficient, not necessary, gate. -/
theorem sufficient_signed_gate (W G phiInf B D0 D1 alpha beta C : ℝ)
    (hW : W = (4/7)*(G+phiInf)+B)
    (hB : B ≤ (13/14)*D0+(17/7)*D1)
    (hG : G+phiInf ≤ (7/4)*((alpha-13/14)*D0+(beta-17/7)*D1+C)) :
    W ≤ alpha*D0+beta*D1+C := by nlinarith

/-- The constant is rescaled explicitly: C on the GS side yields 4C/7. -/
theorem strong_ciani_gate (W G phiInf B D0 D1 C : ℝ)
    (hW : W = (4/7)*(G+phiInf)+B)
    (hB : B ≤ (13/14)*D0+(17/7)*D1)
    (hG : G+phiInf ≤ D0/8-6*D1+C) :
    W ≤ D0-D1+(4/7)*C := by linarith

theorem coefficient_three_gate (W G phiInf B D0 D1 C : ℝ)
    (hW : W = (4/7)*(G+phiInf)+B)
    (hB : B ≤ (13/14)*D0+(17/7)*D1)
    (hG : G+phiInf ≤ (29/8)*D0+D1+C) :
    W ≤ 3*(D0+D1)+(4/7)*C := by linarith

/-- Extension to the delta-F ledger consumes its lower wall explicitly. -/
theorem delta_lower_wall_consumer (W D delta C lower : ℝ)
    (hW : W ≤ 3*D+C) (hdelta : lower ≤ delta) :
    W ≤ 3*(D+delta)+(C-3*lower) := by linarith

/-- Alternative modular description from explicit finite-order, modular-degree
and Noether-degree equations. The equations themselves are not geometric proofs. -/
theorem modular_description (W h H D0 D1 index ord logChi delta c : ℝ)
    (hIndex : index = H+2*D1)
    (hOrd : ord = 2*index+2*(D0+D1))
    (hModular : 18*h = ord-logChi)
    (hNoether : 12*h = W+D0+D1+delta-c) :
    W = (4/3)*H+D0/3+3*D1-(2/3)*logChi-(delta-c) := by linarith

end ArithCoh.Parshin.CorrectedArakelov
