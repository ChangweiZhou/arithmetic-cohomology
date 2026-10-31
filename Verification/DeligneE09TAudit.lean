import RequestProject.Deligne.FRR.E09Minimal

/-! Axiom audit for E09 step (2), local part at the cusp (worker wF1): the Tate curve over `ℤ⟦q⟧`
has `Δ = q·unit` and unit `c₄`; every specialisation `q ↦ q₀` over a DVR is a minimal equation with
`val(Δ_min) = val(q₀)`, and for `v(q₀) > 0` its reduction is the nodal cubic `y² + xy = x³`
(unique singular point `(0, 0)`, bad reduction). -/

open ArithCoh.Deligne.FRR

#print axioms frrTate_twelve_dvd
#print axioms frrTateA6Coeff_mul_twelve
#print axioms frrTateA6_coeff_mul_twelve
#print axioms frrTate_Δ_formula
#print axioms frrTate_Δ_eq
#print axioms frrTate_c₄_eq
#print axioms frrTate_c₄_isUnit
#print axioms frrTate_c₆_eq
#print axioms frrTate_map_Δ_associated
#print axioms frrTate_map_constantCoeff
#print axioms frrNodalCubic_Δ
#print axioms frrNodalCubic_c₄
#print axioms frrNodalCubic_singular_iff
#print axioms frr_valuation_c₄_le_one
#print axioms frr_valuation_unit
#print axioms frr_isMinimal_of_c₄
#print axioms frrTate_baseChange_isMinimal
#print axioms frrTate_baseChange_valuation_Δ
#print axioms frrTate_integralModel
#print axioms frrTate_reduction
#print axioms frrTate_reduction_singular_iff
#print axioms frrTate_not_isGoodReduction
