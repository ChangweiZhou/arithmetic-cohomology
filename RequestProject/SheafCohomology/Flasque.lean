module

public import RequestProject.SheafCohomology.CechCriterion
public import RequestProject.SheafCohomology.FlasqueCore
public import RequestProject.SheafCohomology.InjectiveFlasqueCore

/-!
# Injective abelian sheaves are flasque; flasque sheaves have trivial Čech `H¹` on finite covers

For abelian sheaves on a topological space `X`:

* `injective_sres_surjective`: if `I` is an injective object of the category of abelian sheaves,
  then every restriction map `I(W) → I(W')` (`W' ≤ W`) is surjective (`I` is *flasque*). The proof:
  `ℤ[W'] → ℤ[W]` is a monomorphism of sheaves (it is objectwise injective before sheafification,
  and sheafification preserves monomorphisms), so `Hom(ℤ[W], I) → Hom(ℤ[W'], I)` is onto; under
  `Hom(ℤ[W], I) ≃ I(W)` this map is restriction.
* `cechH1Trivial_of_flasque`: if all restriction maps of `F` are surjective, then every Čech
  1-cocycle of `F` on a finite family of opens is a coboundary. The proof is by induction on the
  number of opens: the new local sections are glued and then extended using flasqueness.
-/

