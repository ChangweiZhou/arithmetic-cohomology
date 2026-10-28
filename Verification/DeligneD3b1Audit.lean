import RequestProject.Deligne.DetPairing

/-! Axiom audit for Deligne D3b-1: the Deligne pairing `⟨L, M⟩ = det Rf_*((L−𝒪)(M−𝒪))` for
arbitrary line bundles on two-chart curves; (7.2.1); the cube (biadditivity); `𝒪(D − E)`;
divisors meeting both charts. -/

open ArithCoh.Deligne

#print axioms CBun.swap
#print axioms divStep
#print axioms pairingMul
#print axioms lamCongr
#print axioms pairDetComm
#print axioms pairLines
#print axioms pairDetDivisor
#print axioms cubeSwap
#print axioms pairDetAdd
#print axioms pairDetAddLeft
#print axioms pairDetDiff
#print axioms pairDetTwoCharts
