import RequestProject.Parshin.IterationEighteen.JetCotangent
import RequestProject.Parshin.IterationEighteen.K4Quartic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationEighteen
instance seven_prime : Fact (Nat.Prime 7) := ⟨by decide⟩

def k4Shifted (i : Fin 6) : JetAmbient :=
  let u := (k4NodeFirst i:JetAmbient)+MvPolynomial.X 0
  let v := (k4NodeSecond i:JetAmbient)+MvPolynomial.X 1
  u*v*(1+u+v)+MvPolynomial.C 7*(1+u^4+v^4)

theorem k4_shift_jet (i : Fin 6) :
    jetEvaluation 7 (k4Shifted i)=
      k4Chart i (k4NodeFirst i:ZMod 49) (k4NodeSecond i:ZMod 49) := by
  rw [(k4_chart_uniform i _ _).1]
  have h7 : MvPolynomial.constantCoeff (7:JetAmbient)=(7:ℤ) := by
    change MvPolynomial.constantCoeff (MvPolynomial.C (7:ℤ))=7
    exact MvPolynomial.constantCoeff_C (Fin 2) (7:ℤ)
  simp [k4Shifted,jetEvaluation,h7]

theorem k4_shift_residue (i : Fin 6) : residueEvaluation 7 (k4Shifted i)=0 := by
  change jetReduction 7 (jetEvaluation 7 (k4Shifted i))=0
  rw [k4_shift_jet,(k4_chart_uniform i _ _).1]
  simp only [map_add,map_mul,map_one,map_pow,map_ofNat,map_intCast]
  fin_cases i <;> decide

/-- All six actual localized equations have nonzero cotangent class.
Regularity/dimension of their hypersurface quotients is a further theorem. -/
theorem k4_six_localized_cotangent (i : Fin 6) :
    algebraMap JetAmbient (PointLocal 7) (k4Shifted i)∈
      IsLocalRing.maximalIdeal (PointLocal 7) ∧
    algebraMap JetAmbient (PointLocal 7) (k4Shifted i)∉
      (IsLocalRing.maximalIdeal (PointLocal 7))^2 := by
  apply localized_jet_cotangent 7 (k4_shift_residue i)
  rw [k4_shift_jet]
  exact (k4_six_node_certificates i).2.2.2.2

end ArithCoh.Parshin.IterationEighteen
