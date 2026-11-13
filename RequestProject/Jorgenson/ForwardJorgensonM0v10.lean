module

public import RequestProject.Jorgenson.ForwardJorgensonM0v9
public import RequestProject.Jorgenson.ThetaC5.FibreResidual

/-!
# Milestone M0v10: the torus `h⁰` and the fibre residual of C5 discharged

The C5 residual `ThetaC5.TowerThetaResidual` of M0v9 is reduced to
`ThetaC5.TowerThetaResidual2` (`ThetaC5/FibreResidual`): the theta-nulls `θ(0, Ω) ≠ 0` and
`h⁰ = 0` of the two bases of each pair `n + 1`.

* `torus_h0` is proved (`ThetaC5/Torus`, Liouville for the anti-periodic lift of a section of
  the even spin structure of the flat torus);
* `hRF₁`, `hRF₀` are proved from base `h⁰ = 0` (`ThetaC5/Fibre`: the uniform spin gap of the
  fibres gives fibre `h⁰ = 0` eventually, so the implication `SpinPicNoSection` holds).

* **`jorgenson_theorem_3_13_M0v10`**: Theorem 3.13 on `M0ClassV2` from `hD`, `Gs`, `R`.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace ArithCoh.Jorgenson.ForwardJorgensonM0v10

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardJorgensonM0v7 ArithCoh.Jorgenson.ForwardJorgensonM0v8
open ArithCoh.Jorgenson.ForwardJorgensonM0v9

/-- **Milestone M0v10**: Theorem 3.13 on `M0ClassV2` from `hD`, `Gs` and the base residual
`TowerThetaResidual2` (theta-nulls and `h⁰ = 0` of the bases of the pairs `n + 1`). -/
theorem jorgenson_theorem_3_13_M0v10 (hD : CitedDeligne)
    (Gs : JoLu.GluingGateScalarMatched towerSupply7)
    (R : ThetaC5.TowerThetaResidual2)
    (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  jorgenson_theorem_3_13_M0v9 hD Gs R.toResidual X hX

end ArithCoh.Jorgenson.ForwardJorgensonM0v10
