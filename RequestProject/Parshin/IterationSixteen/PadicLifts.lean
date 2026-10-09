import RequestProject.Parshin.IterationSixteen.LocalCertificates

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationSixteen
open IterationThirteen

theorem padic_first_order {p : ℕ} [Fact p.Prime] (c : ℕ)
    (hc : c.Coprime p) (r : ℤ_[p]) :
    IsDiscreteValuationRing.addVal ℤ_[p] ((p:ℤ_[p])*((c:ℤ_[p])+p*r))=1 := by
  letI : HenselianLocalRing ℤ_[p] := provedPadicHenselian p
  have hpm : (p:ℤ_[p])∈IsLocalRing.maximalIdeal ℤ_[p] :=
    PadicInt.irreducible_p.not_isUnit
  have hu : IsUnit (c:ℤ_[p]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr hc.symm)
  have hunit : IsUnit ((c:ℤ_[p])+p*r) := unit_of_congruent_unit hu (by
    simpa using (IsLocalRing.maximalIdeal ℤ_[p]).mul_mem_right r hpm)
  obtain ⟨u,heq⟩ := hunit
  apply IsDiscreteValuationRing.addVal_def _ u PadicInt.irreducible_p 1
  rw [pow_one,heq,mul_comm]

/-- For each of the fourteen listed classes, every actual p-adic lift of
both local coordinates has equation value of valuation exactly one. The
completed node chart and the regular-local scheme theorem are not assumed
or asserted by this numerical local-algebra statement. -/
theorem all_padic_lift_orders (i : Fin 14)
    (u v : ℤ_[nodePrime i]) :
    IsDiscreteValuationRing.addVal ℤ_[nodePrime i]
      (chartValue i ((nodeFirst i:ℤ_[nodePrime i])+(nodePrime i:ℤ_[nodePrime i])*u)
        ((nodeSecond i:ℤ_[nodePrime i])+(nodePrime i:ℤ_[nodePrime i])*v))=1 := by
  rw [all_lift_identity]
  exact padic_first_order _ (node_value_residues_coprime i) _

end ArithCoh.Parshin.IterationSixteen
