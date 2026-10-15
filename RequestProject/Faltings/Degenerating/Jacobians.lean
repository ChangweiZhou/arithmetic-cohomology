module

public import RequestProject.Faltings.Degenerating.Jacobians_Lemma1
public import RequestProject.Faltings.Degenerating.Jacobians_Lemma3

/-!
# §3 Jacobians of degenerating curves — assembly

Thin assembly re-exporting `Jacobians_Defs`, `Jacobians_Defs2`,
`Jacobians_Lemma1/2/3`: dual graph, chain complex, pairing `b`,
Jacobian model interface, theta data with Lemma 1's conclusion.
-/

/-- The §3 package: setup + Jacobian model + theta data. -/
public structure Section3Package where
  setup : SemistableSetup
  jacobian : JacobianModel setup.Δ
  theta : ThetaData

/-- Lemma 1 via the package. -/
public theorem Section3Package.theta_unique (P : Section3Package) (M' : P.theta.P)
    (hM' : M' * M' = P.theta.omega)
    (hpar' : ∀ t : P.theta.P, t * t = 1 → P.theta.par (M' * t) = P.theta.par M') :
    ∃ t : P.theta.P, t * t = 1 ∧ M' = P.theta.M * t :=
  P.theta.unique_up_to_twoTorsion M' hM' hpar'
