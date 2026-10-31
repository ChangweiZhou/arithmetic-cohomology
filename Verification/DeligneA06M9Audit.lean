import RequestProject.Deligne.ChartLocalMonogenic

/-! Axiom audit for A06 M9: local monogenicity of chart rings (`A_{(x−a)} ≅ ℂ[x]_{(x−a)}[X]/(f)`)
from local cyclicity of `Ω`. -/

open ArithCoh.Deligne.A06.LC

#print axioms cotDer
#print axioms exists_adjoin_eq_top_local
#print axioms adjoin_pi_eq_top
#print axioms exists_adjoin_eq_top
#print axioms adjoin_eq_top_of_mod
#print axioms aeval_cp
#print axioms monoEquiv
#print axioms finite_quot
#print axioms exists_gen_loc
#print axioms LocCyc.of_algEquiv
#print axioms isMaximal_X_sub_C
#print axioms res_surj_X_sub_C
#print axioms locCyc_bloc
#print axioms exists_gen_bloc
#print axioms blocEquiv
#print axioms locCyc_adjoinRoot
