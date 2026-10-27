import RequestProject.Mumford.UniversalWeierstrass.Closing

/-! Axiom audit for the universal-Weierstrass MUM closing theorem
(`docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md`). The receipt with the actual output is
committed under `verification/universal_weierstrass/`. -/

open ArithCoh.UniversalWeierstrass

#print axioms universalWeierstrass_mumford
#print axioms mumford_iso
#print axioms mumfordSection_scale
#print axioms mumfordSection_univ_unique
#print axioms mumfordSection_univ_ne_zero
#print axioms h1Scale_xi
#print axioms h1Equiv_xi
#print axioms h0Equiv_one0
#print axioms range_cechD
#print axioms ovRing_isLocalization
#print axioms scale_eval₂_root
#print axioms mumfordSection_shift
#print axioms h1Shift_xi
#print axioms h1BC_xi
#print axioms h1Equiv_h1BC
#print axioms Wuniv_map_classify
#print axioms lambdaPow12Map_mumfordSection
#print axioms h0Map_one0
-- M1 (2026-10-27)
#print axioms universalWeierstrass_mumford_M1
#print axioms mumfordSection_change
#print axioms mumfordSection_shear
#print axioms coeffXi_eq_of_rel
#print axioms h1Shear_unique
#print axioms glue_two
#print axioms lambdaPow12BCIso_mumfordSection
#print axioms lambdaPow12BCIso_tprod
#print axioms lambdaBCIso_tmul
#print axioms dualBC_unique
#print axioms h0BC_chart
