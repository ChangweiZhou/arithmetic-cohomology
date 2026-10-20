import ActualOriginalThetaResidueLocal
import ActualOriginalThetaDivisionChartResidue

/-!
# Construction of the original marked residue `OriginalPointResidue` (Gate A, residue step)

`ActualOriginalThetaResidueLocal.OriginalPointResidue` was previously only an INPUT type: a
rational closed point of the ACTUAL division normalization (integral closure of `K[x_generic]`
in the original division field `QFieldX E level`), with constants pinned, at which BOTH
generic division coordinates are regular with the actual Tate covering point's values
`ptX/ptY (evaluationPoint … z j)`.

Here it is CONSTRUCTED, for every bad index `w ∈ D.VBad`, every original root `z` and every label
`j`, from:
* the marked normalization chart `chartEquiv` (`…DivisionChartIso`) on the SAME curve
  `E = (localCurve h27 D w).E` and level `(localCurve h27 D w).level`;
* `local_level : level = D.ℓ`, hence `effLevel level = D.ℓ` (`D.ℓ ≥ 5`);
* the actual non-torsion fact `D.ℓ • evaluationPoint ≠ 0`, derived from
  `D.ℓ • evaluationPoint = muMinus ≠ 0` (`evaluationPoint_not_torsion`);
* the bad-place fact `IsBadK D (D.V.sectFin w)`, DERIVED from `hw : w ∈ D.VBad` by
  `ValuationSection.isBadPlace_sectFin` (no extra compatibility premise).

The residue ideal is the kernel of evaluation at the actual point; the `x`/`y` fractions are the
literal coordinates over denominator `1`.  No path, Galois section, arithmetic projection or
theta/q identity is assumed or produced here.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaResidueConstruction
open NumberField WeierstrassCurve Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualOriginalThetaQEvaluationPoints
open ActualOriginalThetaResidueLocal ActualOriginalThetaDivisionChartResidue
open ActualInitialThetaGaussianPilot
attribute [local instance low] Classical.propDecidable
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)
variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)

include hw

/-- The selected place of `K` over a bad index is bad (derived from `hw`). -/
theorem selected_isBadK : Iut.IsBadK D (D.V.sectFin w) :=
  D.V.isBadPlace_sectFin hw

/-- `effLevel` of the actual local level is the original prime `ℓ`. -/
theorem effLevel_local_level : Genuine.effLevel (localCurve h27 D w).level = D.ℓ := by
  rw [local_level h27 D w hw]
  have h5 : 5 ≤ D.ℓ := D.prime.five_le
  unfold Genuine.effLevel
  rw [if_neg (by omega)]

/-- The actual evaluation point is not `ℓ`-torsion: `ℓ • P_j = muMinus ≠ 0`. -/
theorem ell_smul_evaluationPoint_ne_zero :
    D.ℓ • evaluationPoint h27 D htwo w hw z j ≠ 0 := fun h =>
  evaluationPoint_not_torsion h27 D htwo w hw (selected_isBadK h27 D w hw) z j
    ((AddSubgroup.torsionBy.nsmul_iff).mpr h)

/-- **The constructed original marked residue** at the exact evaluation point; the
non-torsion condition `effLevel level • P_j ≠ 0` is discharged from `ℓ • P_j = muMinus ≠ 0`. -/
def originalPointResidue : OriginalPointResidue h27 D w htwo hw z j :=
  pointResidueOfPoint (E h27 D w) (localCurve h27 D w).level
    (evaluationPoint h27 D htwo w hw z j) (by
      rw [effLevel_local_level h27 D w hw]
      exact ell_smul_evaluationPoint_ne_zero h27 D w htwo hw z j)

end Iut.SourceFaithful.ActualOriginalThetaResidueConstruction
