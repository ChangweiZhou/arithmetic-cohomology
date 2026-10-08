import RequestProject.Parshin.IterationFourteen.ArithmeticSpecialization
import RequestProject.Parshin.IterationThirteen.PadicCritical

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationFourteen
open IterationThirteen

/-- Every 61-adic lift in each of the three residue classes already has
critical-value order one. Existence of critical lifts is not an assumption
of this value theorem, and is not asserted by it. -/
theorem padic61_all_lift_orders (a b : ℤ_[61]) :
    IsDiscreteValuationRing.addVal ℤ_[61]
      (smoothing 7 (10+61*a) (10+61*b) 1)=1 ∧
    IsDiscreteValuationRing.addVal ℤ_[61]
      (smoothing 7 (30+61*a) (43+61*b) 1)=1 ∧
    IsDiscreteValuationRing.addVal ℤ_[61]
      (smoothing 7 (43+61*a) (30+61*b) 1)=1 := by
  letI : HenselianLocalRing ℤ_[61] := provedPadicHenselian 61
  have h61m : (61:ℤ_[61])∈IsLocalRing.maximalIdeal ℤ_[61] :=
    PadicInt.irreducible_p.not_isUnit
  have hunitNat (c : ℕ) (hc : c.Coprime 61) : IsUnit (c:ℤ_[61]) := by
    apply PadicInt.isUnit_iff.mpr
    exact PadicInt.norm_natCast_eq_one_iff.mpr hc.symm
  have hu (c : ℕ) (hc : c.Coprime 61) (r : ℤ_[61]) :
      IsUnit ((c:ℤ_[61])+61*r) :=
    unit_of_congruent_unit (hunitNat c hc) (by
      simpa using (IsLocalRing.maximalIdeal ℤ_[61]).mul_mem_right r h61m)
  have hv (c : ℕ) (hc : c.Coprime 61) (r : ℤ_[61]) :
      IsDiscreteValuationRing.addVal ℤ_[61] (61*((c:ℤ_[61])+61*r))=1 := by
    obtain ⟨u,heq⟩ := hu c hc r
    apply IsDiscreteValuationRing.addVal_def _ u PadicInt.irreducible_p 1
    rw [pow_one,heq,mul_comm]
    norm_num
  rw [integral_lift_identity1,integral_lift_identity2,integral_lift_identity3]
  exact ⟨hv _ (by decide) _,hv _ (by decide) _,hv _ (by decide) _⟩

end ArithCoh.Parshin.IterationFourteen
