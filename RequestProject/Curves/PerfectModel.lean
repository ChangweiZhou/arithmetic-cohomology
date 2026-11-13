module

public import RequestProject.Arith.CompactConeQuasiIso
public import RequestProject.Arith.ProjectiveTwoTermLiftingCore
public import RequestProject.Arith.ProjectiveRangeLiftingCore

/-!
# Round 4C (C8, C9): finite free two-term models and their independence

Let `δ : C⁰ → C¹` be any two-term complex of `R`-modules (below: the actual Čech complex of a line
bundle, whose terms are huge and not finitely generated).

## Lifting through quasi-isomorphisms (for C9)

* `exists_lift_of_quasiIso`: if `P⁰`, `P¹` are projective, `p : P → C` is any chain map and
  `q : Q → C` a quasi-isomorphism, there is a chain map `u : P → Q` with `q ∘ u ≃ p`
  (chain homotopy).
* `homotopy_of_comp_homotopy`: if `P¹` is projective and `q` is a quasi-isomorphism, any two
  `u, u'` with `q ∘ u ≃ q ∘ u'` are homotopic.  So the lift is unique up to homotopy.
* `isQuasiIso_of_comp_homotopy`: if `p` is also a quasi-isomorphism, so is `u`.

## Finite free models over `ℤ` (C8)

* `FiniteFreeModel δ`: a two-term complex `d : P⁰ → P¹` of **finitely generated free** abelian
  groups with a **quasi-isomorphism** `P → C`.  Its `H¹ = coker d` is identified with `H¹(C)`,
  torsion included (nothing is assumed projective about `H¹`).
* `exists_finiteFreeModel`: such a model exists as soon as `H⁰(C) = ker δ` is finitely generated
  and torsion-free and `H¹(C) = coker δ` is finitely generated.  Construction:
  `P¹ = ℤ^m ↠ H¹(C)`, `K = ker(P¹ → H¹(C))` (free), `P⁰ = ℤ^r ⊕ K` with `ℤ^r ≅ H⁰(C)`,
  `d(a, k) = k`.

## Canonical comparison of compact cohomology (C9)

* `FiniteFreeModel.comparison`: a chain map `M → M'` over `C` (unique up to homotopy).
* `FiniteFreeModel.cmpEquiv0/1/2`: the induced isomorphisms `H^i_cmp(M) ≃ H^i_cmp(M')`
  (Round-4A D1).
* `FiniteFreeModel.cmp1_eq_of_over`: **every** chain map `u : M → M'` with `p' ∘ u ≃ p` induces the
  same map on `H^i_cmp` as the canonical comparison; `cmpEquiv1_trans`, `cmpEquiv1_refl`:
  coherence.  Definitional equality across models is not claimed.
-/

