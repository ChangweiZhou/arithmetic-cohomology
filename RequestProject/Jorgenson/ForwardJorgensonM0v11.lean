module

public import RequestProject.Jorgenson.ForwardJorgensonM0v10
public import RequestProject.Jorgenson.ThetaC5.Refined

/-!
# Milestone M0v11: C5 discharged on the refined tower

The route-D tower is rebuilt with the step index chosen where the fibre inherits the base
invariants `θ(0, Ω) ≠ 0` and `h⁰ = 0` (`Degeneration/TowerRefinedStep`,
`Degeneration/TowerRefinedAssembly`: `towerSupplyR' E`, `towerFayR' E` for any extra eventual
predicate `E`; `towerSupplyR = towerSupplyR' Extra.none`). By induction from the flat torus every
base is good, so the C5 input `CitedThetaEvV3` is proved for it (`ThetaC5.refinedThetaEvV3`), as
are the low-genus models (`ThetaC5.lowGenusModelsR_refined`) and the capped gap
(`cappedGapResiduals_of_thetaV3`, generic in the supply).

* **`jorgenson_theorem_3_13_M0v11'`**: Theorem 3.13 on `M0ClassV2` from `hD` and the scalar
  matched gate `Gs` of `towerSupplyR' E`;
* **`jorgenson_theorem_3_13_M0v11`**: the case `E = Extra.none`.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace ArithCoh.Jorgenson.ForwardJorgensonM0v11

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardJorgensonM0v3 ArithCoh.Jorgenson.ForwardJorgensonM0v4
open ArithCoh.Jorgenson.Degeneration.TowerRefined ArithCoh.Jorgenson.Degeneration.TowerLowGenus

/-- **The capped residual of every pair from the bases' `h⁰ = 0`**, for any supply. -/
theorem cappedGapResiduals_of_thetaV3 {S : SupplyOfPairs} {F : FayBaseDataEv S}
    (T : CitedThetaEvV3 S F) (r₀ : ℝ) : Gluing.FibreMatched.CappedGapResiduals S r₀ := fun n =>
  ⟨Gluing.ExteriorGap.gluingAssembly_cappedUniformGap _ _ _ _ _ _ _ _ _
      (Gluing.ExteriorGap.baseExteriorCoercive_of_noHarmonic _ _ _ _ _ _ _ _ _ _ (T.hS₁ n)) r₀,
    Gluing.ExteriorGap.gluingAssembly_cappedUniformGap _ _ _ _ _ _ _ _ _
      (Gluing.ExteriorGap.baseExteriorCoercive_of_noHarmonic _ _ _ _ _ _ _ _ _ _ (T.hS₀ n)) r₀⟩

/-- **Theorem 3.13 for a supply with proved C5 and low-genus input**, from `hD` and the scalar
matched gate (the gluing residuals through the capped gap at `r₀ = 1/16`). -/
theorem jorgenson_theorem_3_13_of_supply (S : SupplyOfPairs) (F : FayBaseDataEv S)
    (L : LowGenusModelsR S F) (T : CitedThetaEvV3 S F) (hD : CitedDeligne)
    (Gs : JoLu.GluingGateScalarMatched S) (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  jorgenson_theorem_3_13_M0v4R S F L hD (JoLu.citedJoLuOnPairs_of_scalarGate S Gs) T
    (Gluing.GluingAssembly.gluingGateMatched_of_residualsEv S F T.toCitedThetaEv
      (r₀ := 1 / 16) (by norm_num) (by norm_num)
      (Gluing.FibreMatched.gateResiduals_of_capped S (by norm_num) (by norm_num)
        (cappedGapResiduals_of_thetaV3 T (1 / 16)))) X hX

/-- **Milestone M0v11, with an extra eventual predicate `E` on the step index**: Theorem 3.13 on
`M0ClassV2` from `hD` and the scalar matched gate of the refined supply `towerSupplyR' E`. -/
theorem jorgenson_theorem_3_13_M0v11' (E : Extra) (hD : CitedDeligne)
    (Gs : JoLu.GluingGateScalarMatched (towerSupplyR' E))
    (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  jorgenson_theorem_3_13_of_supply (towerSupplyR' E) (towerFayR' E)
    (ThetaC5.lowGenusModelsR_refined E) (ThetaC5.refinedThetaEvV3 E) hD Gs X hX

/-- **Milestone M0v11**: Theorem 3.13 on `M0ClassV2` from `hD` and the scalar matched gate `Gs`
of the refined tower supply `towerSupplyR` (C5 proved). -/
theorem jorgenson_theorem_3_13_M0v11 (hD : CitedDeligne)
    (Gs : JoLu.GluingGateScalarMatched towerSupplyR)
    (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  jorgenson_theorem_3_13_M0v11' Extra.none hD Gs X hX

end ArithCoh.Jorgenson.ForwardJorgensonM0v11
