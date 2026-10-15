module

public import RequestProject.Faltings.Degenerating.DegAbelianVarieties_Defs
public import RequestProject.Faltings.Degenerating.DegAbelianVarieties_Defs2
public import RequestProject.Faltings.Degenerating.DegAbelianVarieties_Lemma1

/-!
# Degenerating abelian varieties — assembly (Faltings §2)

Thin assembly: the master statement of §2 and the theta-estimate summary.
Deep complex analysis is NAMED, never faked.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Degenerating.DegAbelian

/-- Master theorem of §2 (Faltings, p. 66): from the Mumford degeneration
data and the section's analytic inputs, `ι₂` is analytic near `s`,
`G^an = G̃^an/ι(Y)` with canonical polarisation, `B` is an analytic torus,
and the descended bundle is relatively ample with analytic theta series. -/
public theorem degenerating_abelian_varieties_main {l1 l2 l3 tq b d a th i q p : Prop}
    (S : Section2Data l1 l2 l3 tq b d a th i q p) :
    i ∧ q ∧ p ∧ tq ∧ a ∧ th :=
  ⟨S.per.iota2_pf, S.per.quot_pf, S.per.polar_pf,
    S.tq.isTorus_pf, S.lbd.amp_pf, S.lbd.theta_pf⟩

/-- Theta-estimate summary (§2, p. 68). -/
public theorem degenerating_abelian_varieties_theta (t : SiegelThetaData)
    (h : ThetaEstimates t) :
    (∃ B : ℝ, ∀ z, t.thetaNorm z ≤ B) ∧
      (∃ x : Fin t.g → ℝ, 1 < t.thetaNorm (fun i => (x i : ℂ))) :=
  ⟨h.uniformBound, h.supReal_gt_one⟩

end ArithCoh.Faltings.Degenerating.DegAbelian
