import RequestProject.Deligne.SymmP1

/-! Axiom audit for Deligne H3b (worker H): the local symbol (Weil reciprocity in determinant
form), `prComm` on symbols of disjoint moving sections, Deligne's symmetry characterized on
symbols, `prSymm` with true degrees is Deligne's symmetry, and the `ℙ¹_R` regressions. -/

open ArithCoh.Deligne ArithCoh.Deligne.P1Cover

#print axioms localSymbol
#print axioms P1Cover.commΔ_coprime
#print axioms P1Cover.fstep_commute_gen
#print axioms P1Cover.symbE_apply
#print axioms P1Cover.dSymb
#print axioms P1Cover.ext_frames
#print axioms P1Cover.symb_key
#print axioms P1Cover.prComm_dSymb
#print axioms P1Cover.prSymmDeg_isDeligneSymm
#print axioms P1Cover.prSymm_eq_prSymmDeg
#print axioms P1Cover.prSymm_isDeligneSymm
#print axioms P1Cover.isUnit_Nm_of_coprime
#print axioms P1Cover.exists_smul_symbE
#print axioms P1Cover.isDeligneSymm_unique
#print axioms P1Cover.monicSec_d
#print axioms P1Cover.Nm_monicSec
#print axioms P1Cover.p1_prComm_symbE
#print axioms P1Cover.prSymmDeg_self_of_deg_one
#print axioms P1Cover.secLin_coprime
#print axioms P1Cover.p1_prSymmDeg_O1
