import RequestProject.Mumford.GlobalMumford

/-! Axiom receipts and regressions for the generic-section route to the global Mumford isomorphism
(`docs/MUM_GENERIC_SECTION_DESCENT_2026-10-04.md`).

Every endpoint below is proved from explicit hypotheses. The external inputs of the route enter
only as hypotheses of `ArithCoh.Mumford.mumford_generic_section_descent`:
- the generic smooth Mumford isomorphism `μ`;
- the integral `N`-th power `Φ_N = u · μ^{⊗N}`.

No Mumford isomorphism is assumed anywhere in the project. -/

open IsDedekindDomain FractionalIdeal nonZeroDivisors

/-- Regression for the universal scalar (Part V). `2` is not a unit of `ℤ`. So, by
`integral_iff_spanSingleton_eq_one`, a universal scalar `c = 2` in `Φ_N = c μ^{⊗N}` would make `μ`
fail to carry `L₁` onto `L₂`. -/
example : spanSingleton ℤ⁰ (2 : ℚ) ≠ 1 := by
  rw [← spanSingleton_one, Ne, spanSingleton_eq_spanSingleton]
  rintro ⟨z, hz⟩
  rcases Int.units_eq_one_or z with rfl | rfl <;> norm_num [Units.smul_def] at hz

/-- Regression for the sign: `c = -1` is a unit, so the descent applies with `u = -1`. -/
example : spanSingleton ℤ⁰ (algebraMap ℤ ℚ ((-1 : ℤˣ) : ℤ)) = 1 :=
  ArithCoh.Mumford.spanSingleton_algebraMap_unit (-1)

#print axioms ArithCoh.Mumford.fractionalIdeal_eq_one_of_count_eq_zero
#print axioms ArithCoh.Mumford.nthPower_lattice_eq_one_implies_lattice_eq_one
#print axioms ArithCoh.Mumford.eq_of_pow_eq_pow
#print axioms ArithCoh.Mumford.eq_spanSingleton_of_pow_eq_spanSingleton_pow
#print axioms ArithCoh.Mumford.exists_generator_iff_exists_generic_root
#print axioms ArithCoh.Mumford.exists_unit_eq_of_pow_eq_unit
#print axioms ArithCoh.Mumford.powLattice_lineSpan
#print axioms ArithCoh.Mumford.powLattice_map
#print axioms ArithCoh.Mumford.tprod_const_ne_zero
#print axioms ArithCoh.Mumford.tensorLattice_lineSpan
#print axioms ArithCoh.Mumford.tmul_ne_zero_of_ne_zero
#print axioms ArithCoh.Mumford.dualLattice_lineSpan
#print axioms ArithCoh.Mumford.isLineLattice_of_isLattice
#print axioms ArithCoh.Mumford.IsLineLattice.exists_eq_lineSpan
#print axioms ArithCoh.Mumford.IsLineLattice.powLattice
#print axioms ArithCoh.Mumford.IsLineLattice.tensorLattice
#print axioms ArithCoh.Mumford.IsLineLattice.dualLattice
#print axioms ArithCoh.Mumford.sectionOrd_powLattice
#print axioms ArithCoh.Mumford.sectionOrd_tensorLattice
#print axioms ArithCoh.Mumford.sectionOrd_dualLattice
#print axioms ArithCoh.Mumford.sectionOrd_divisorLine
#print axioms ArithCoh.Mumford.eq_span_iff_forall_sectionOrd_eq_zero
#print axioms ArithCoh.Mumford.powLattice_injective
#print axioms ArithCoh.Mumford.sectionOrd_eq_zero_of_tensorPower
#print axioms ArithCoh.Mumford.tensorPower_generator_descends
#print axioms ArithCoh.Mumford.rationalSection_integral_of_tensorPower_integral
#print axioms ArithCoh.Mumford.latticeEquivOfGenerator
#print axioms ArithCoh.Mumford.latticeEquivOfGenerator_self
#print axioms ArithCoh.Mumford.map_scaledTensorPower_lineSpan
#print axioms ArithCoh.Mumford.integral_iff_spanSingleton_eq_one
#print axioms ArithCoh.Mumford.mumford_generic_section_descent
#print axioms ArithCoh.Mumford.mumfordLatticeEquiv
#print axioms ArithCoh.Mumford.mumfordSection_generates
#print axioms ArithCoh.Mumford.mumfordTrivialization
#print axioms ArithCoh.Mumford.sectionOrd_mumford_correction
#print axioms ArithCoh.Mumford.sectionOrd_mumford_correction_eq_zero_iff
#print axioms ArithCoh.Mumford.discriminant_node_order
#print axioms ArithCoh.Mumford.isLineLattice_detIdeal
