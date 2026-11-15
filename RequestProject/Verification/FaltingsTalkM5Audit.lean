import RequestProject.FaltingsTalk.X0NAsymptotics

/-! Axiom audit for Faltings talk §4, M5: the typed package `X0NArakelovModel` for the regular
model of `X₀(N)` (prime `N ≡ 1 mod 12`), the special fibre computations, the consistency
`12·ssCount = N − 1`, the vertical correction of `(0) − (∞)`, Manin–Drinfeld (derived from
the Ogg divisor), the vanishing `(D', D') = 0` via the repo's Faltings–Hriljac radical, the
cusp intersection identities, and the cited asymptotic Prop. -/

open ArithCoh.FaltingsTalk ArithCoh.FaltingsTalk.X0NArakelovModel

#check @X0NArakelovModel
#check @AbbesUllmoOmegaSqAsymptotic
#check @cuspDiv_sq
#check @cusp_intersection
#check @cusp_intersection_omega

#print axioms X0NArakelovModel.fibreN_eq
#print axioms X0NArakelovModel.C0_self
#print axioms X0NArakelovModel.Cinf_self
#print axioms X0NArakelovModel.twelve_ssCount
#print axioms X0NArakelovModel.pair_vertical_off_N
#print axioms X0NArakelovModel.correctedCusp_perp
#print axioms X0NArakelovModel.ogg_mem_trivial
#print axioms X0NArakelovModel.maninDrinfeld
#print axioms X0NArakelovModel.correctedCusp_torsion
#print axioms X0NArakelovModel.correctedCusp_sq_zero
#print axioms X0NArakelovModel.cuspDiv_sq
#print axioms X0NArakelovModel.cusp_intersection
#print axioms X0NArakelovModel.cusp_intersection_omega
