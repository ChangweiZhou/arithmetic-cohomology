import RequestProject.Deligne.WeierstrassTwist
import RequestProject.Mumford.UniversalWeierstrass.LambdaCompare
import RequestProject.Deligne.MumfordWeierstrass

/-! Audit for worker C's MT3: after renaming D4c-2's `lam0Equiv` to `lam0EquivDeligne`,
`Deligne/WeierstrassTwist.lean` and `Mumford/UniversalWeierstrass/LambdaCompare.lean` (and
`Deligne/MumfordWeierstrass.lean`) import together; both declarations are distinct. -/

#check @ArithCoh.UniversalWeierstrass.lam0EquivDeligne
#check @ArithCoh.UniversalWeierstrass.lam0Equiv
#print axioms ArithCoh.UniversalWeierstrass.lam0EquivDeligne
#print axioms ArithCoh.UniversalWeierstrass.lam0Equiv
