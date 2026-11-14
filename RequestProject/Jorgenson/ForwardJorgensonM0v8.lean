module

public import RequestProject.Jorgenson.Gluing.FibreMatched
public import RequestProject.Jorgenson.Gluing.ExteriorCoercive

/-!
# Milestone M0v8: the capped gap discharged from `h⁰ = 0` of the bases

`ExteriorGap.baseExteriorCoercive_of_noHarmonic` gives `BaseExteriorCoercive` for every base with
`h⁰(S) = 0`; `ExteriorGap.gluingAssembly_cappedUniformGap` turns it into
`GluingAssembly.CappedUniformGap` at every cut radius. The `h⁰ = 0` inputs of both bases of every
pair are already the fields `hS₁`, `hS₀` of `CitedThetaEvV3`, so the capped residual
`CappedGapResiduals` of `jorgenson_theorem_3_13_M0v7_capped` is discharged (`r₀ = 1/16`):

* `cappedGapResiduals_of_theta`: `CappedGapResiduals towerSupply7 r₀` from `T.hS₁`, `T.hS₀`;
* **`jorgenson_theorem_3_13_M0v8`**: Theorem 3.13 on `M0ClassV2` with hypotheses `hD`, `Gs`, `T`
  only.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace ArithCoh.Jorgenson.ForwardJorgensonM0v8

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardJorgensonM0v3 ArithCoh.Jorgenson.ForwardJorgensonM0v4
open ArithCoh.Jorgenson.ForwardJorgensonM0v7
open ArithCoh.Jorgenson.Degeneration.TowerFayFinal

/-- **The capped residual of every pair from the bases' `h⁰ = 0`** (fields `hS₁`, `hS₀`). -/
theorem cappedGapResiduals_of_theta (T : CitedThetaEvV3 towerSupply7 towerFay7) (r₀ : ℝ) :
    Gluing.FibreMatched.CappedGapResiduals towerSupply7 r₀ := fun n =>
  ⟨Gluing.ExteriorGap.gluingAssembly_cappedUniformGap _ _ _ _ _ _ _ _ _
      (Gluing.ExteriorGap.baseExteriorCoercive_of_noHarmonic _ _ _ _ _ _ _ _ _ _ (T.hS₁ n)) r₀,
    Gluing.ExteriorGap.gluingAssembly_cappedUniformGap _ _ _ _ _ _ _ _ _
      (Gluing.ExteriorGap.baseExteriorCoercive_of_noHarmonic _ _ _ _ _ _ _ _ _ _ (T.hS₀ n)) r₀⟩

/-- **Milestone M0v8**: Theorem 3.13 on `M0ClassV2` from `hD`, `Gs` and `T` alone (the gluing
residuals of M0v7 discharged through the capped gap, from the `h⁰ = 0` fields of `T`). -/
theorem jorgenson_theorem_3_13_M0v8 (hD : CitedDeligne)
    (Gs : JoLu.GluingGateScalarMatched towerSupply7)
    (T : CitedThetaEvV3 towerSupply7 towerFay7)
    (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  jorgenson_theorem_3_13_M0v7_capped hD Gs T (r₀ := 1 / 16) (by norm_num) (by norm_num)
    (cappedGapResiduals_of_theta T (1 / 16)) X hX

end ArithCoh.Jorgenson.ForwardJorgensonM0v8
