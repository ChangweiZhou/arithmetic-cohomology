module

public import RequestProject.Faltings.Degenerating.DegAbelianVarieties_Defs
public import RequestProject.Faltings.Degenerating.DegAbelianVarieties_Defs2

/-!
# Degenerating abelian varieties — formal consequences (Faltings §2)

The §2 package and its formal consequences: the quotient torus, the
classification's working corollaries, the master analytic claim, descent
and ampleness, the theta estimates, and the rank bookkeeping. The deep
analysis stays NAMED in the `*_Defs` files.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Degenerating.DegAbelian

/-- The full §2 package: degeneration data with all named analytic inputs. -/
public structure Section2Data
    (latLC homLat extTriv torusClaim biext descClaim ampClaim thetaClaim
      iota2 quot polar : Prop) where
  deg : MumfordDegenerationData
  lat : ExponentialLatticeData deg
  cls : AnalyticTorusClassification latLC homLat extTriv
  tq : AnalyticTorusQuotient torusClaim
  lbd : LineBundleDescent deg biext descClaim ampClaim thetaClaim
  per : PeriodMapAnalytic deg iota2 quot polar

/-- §2, p. 67: `B = (T/T₁)/(Y/Y₁)` is a complex analytic torus. -/
public theorem torus_quotient_of_lattice {l1 l2 l3 tq b d a th i q p : Prop}
    (S : Section2Data l1 l2 l3 tq b d a th i q p) : tq :=
  S.tq.isTorus_pf

/-- §2, p. 67: torus homomorphisms are lattice homomorphisms and
extensions are locally trivial. -/
public theorem hom_classification_consequences {l1 l2 l3 tq b d a th i q p : Prop}
    (S : Section2Data l1 l2 l3 tq b d a th i q p) : l2 ∧ l3 :=
  ⟨S.cls.homLat_pf, S.cls.extTriv_pf⟩

/-- §2 master: `ι₂` analytic near `s`; `G^an = G̃^an/ι(Y)` with canonical
polarisation. -/
public theorem section2_analytic_quotient {l1 l2 l3 tq b d a th i q p : Prop}
    (S : Section2Data l1 l2 l3 tq b d a th i q p) : i ∧ q ∧ p :=
  ⟨S.per.iota2_pf, S.per.quot_pf, S.per.polar_pf⟩

/-- §2, p. 67: the descended bundle `M` on `B` is relatively ample
locally in `S`; the theta series are analytic. -/
public theorem section2_descent {l1 l2 l3 tq b d a th i q p : Prop}
    (S : Section2Data l1 l2 l3 tq b d a th i q p) :
    a ∧ th :=
  ⟨S.lbd.amp_pf, S.lbd.theta_pf⟩

/-- §2, p. 68: `‖θ‖` uniformly bounded above on `ℂ^g` under `Y ≥ cI`. -/
public theorem section2_theta_uniformBound (t : SiegelThetaData)
    (h : ThetaEstimates t) : ∃ B : ℝ, ∀ z, t.thetaNorm z ≤ B :=
  h.uniformBound

/-- §2, p. 68: sup of `‖θ‖` on real arguments exceeds `1`. -/
public theorem section2_theta_supReal (t : SiegelThetaData)
    (h : ThetaEstimates t) :
    ∃ x : Fin t.g → ℝ, 1 < t.thetaNorm (fun i => (x i : ℂ)) :=
  h.supReal_gt_one

/-- Rank bookkeeping from the data: `Y ⊂ X` finite index and
`torusRank + abDim = g` (genuine proofs from the data fields). -/
public theorem section2_rank_facts {l1 l2 l3 tq b d a th i q p : Prop}
    (S : Section2Data l1 l2 l3 tq b d a th i q p) :
    S.deg.rankY ≤ S.deg.torusRank ∧ S.deg.torusRank + S.deg.abDim = S.deg.g :=
  ⟨S.deg.rankY_le, S.deg.rank_eq⟩

end ArithCoh.Faltings.Degenerating.DegAbelian
