import RequestProject.Parshin.IterationSixteen.LocalCertificates
import RequestProject.Parshin.IterationSixteen.NumericalClosure

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationSixteen
open IterationFifteen

def logarithmicNodeLedger : ℝ := ∑ i : Fin 14, Real.log (nodePrime i)

/-- An equality of the certified integer/logarithmic ledger. It does not
identify a scheme's boundary degree with this ledger. -/
theorem logarithmic_ledger_candidate : logarithmicNodeLedger=Real.log (candidateNatural:ℝ) := by
  have hc : (candidateNatural:ℝ)=
      2^2*7*79*127*1297*1433*2029^2*1241957*77878579^2*131159911^2 := by
    norm_num [candidateNatural]
  rw [hc]
  simp (disch := norm_num) only [Real.log_mul,Real.log_pow]
  norm_num [logarithmicNodeLedger,Fin.sum_univ_succ,nodePrime]
  ring

/-- Direct node-ledger consumer for the fixed curve. The actual boundary
interpretation and Hodge comparison must be proved for that same curve. -/
theorem fixed_margin_from_node_ledger {G h W D delta : ℝ}
    (hGram : patchGramConstant/(parameter:ℝ)^3≤G)
    (hIntegralHodge : h+(1/2)*Real.log G≤0)
    (hNodeBoundary : D=logarithmicNodeLedger)
    (hArithmeticNoether : 12*h=W+D+delta-12*Real.log (2*Real.pi))
    (hWilms : -6*Real.log (2*Real.pi^4)<delta) : W-3*D< -8*Real.log 2 := by
  apply fixed_conditional_margin hGram hIntegralHodge _ hArithmeticNoether hWilms
  rw [candidate_cast,hNodeBoundary,logarithmic_ledger_candidate]

end ArithCoh.Parshin.IterationSixteen
