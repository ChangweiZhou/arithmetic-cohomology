module

public import RequestProject.Jorgenson.ForwardJorgensonM0v8
public import RequestProject.Jorgenson.ThetaC5.Residual

/-!
# Milestone M0v9: the C5 input reduced to the tower residual

On the route-D tower `towerSupply7` the fields `hm₁, hm₀, hmF₁, hmF₀, mP1, hmP1, p1_h0` of
`CitedThetaEvV3` and the pair-0 base fields `hR₁ 0, hR₀ 0, hS₀ 0` are proved
(`ThetaC5/Genus`, `ThetaC5/P1`, `ThetaC5/ThetaNull`). The theta input `T` of M0v8 is replaced by
`ThetaC5.TowerThetaResidual` (`ThetaC5/Residual`):

* the theta-nulls `θ(0, Ω) ≠ 0` of the two bases of each pair `n + 1`;
* `h⁰ = 0` of the spin structure on the torus base of pair 0 and on the bases of pairs `n + 1`;
* the fibre residual `SpinPicNoSection`, eventually.

* **`jorgenson_theorem_3_13_M0v9`**: Theorem 3.13 on `M0ClassV2` from `hD`, `Gs`, `R`;
* **`jorgenson_theorem_3_13_M0v9_abel`**: the same from the Abel-form residual
  `ThetaC5.TowerThetaAbel` (theta-nulls and `SpinPicNoSection` on every tower surface).
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace ArithCoh.Jorgenson.ForwardJorgensonM0v9

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardJorgensonM0v7 ArithCoh.Jorgenson.ForwardJorgensonM0v8

/-- **Milestone M0v9**: Theorem 3.13 on `M0ClassV2` from `hD`, `Gs` and the C5 residual of the
tower. -/
theorem jorgenson_theorem_3_13_M0v9 (hD : CitedDeligne)
    (Gs : JoLu.GluingGateScalarMatched towerSupply7)
    (R : ThetaC5.TowerThetaResidual)
    (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  jorgenson_theorem_3_13_M0v8 hD Gs R.toCitedThetaEvV3 X hX

/-- **M0v9, Abel form**: the C5 residual as theta-nulls of the tower bases and the theta-free
`SpinPicNoSection` on every tower surface. -/
theorem jorgenson_theorem_3_13_M0v9_abel (hD : CitedDeligne)
    (Gs : JoLu.GluingGateScalarMatched towerSupply7)
    (A : ThetaC5.TowerThetaAbel)
    (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  jorgenson_theorem_3_13_M0v9 hD Gs A.toResidual X hX

end ArithCoh.Jorgenson.ForwardJorgensonM0v9
