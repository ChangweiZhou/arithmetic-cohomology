import GateAPointValue
import GateAPointLift

/-!
# The marked point sections lie in the doubled source subgroup `H` (Gate A, premises `H`, `P`)

`GateAPointLift.nativeCoverPointLift_of_le` produces the point-lift premise for ANY subgroup
`H ≤ Π_Y` containing the image of the marked point section. This module DERIVES that containment
for the canonical doubled subgroup `H = doubledH` (`GateADoubleOriginal`, the fundamental group of
the doubled cover `Ÿ = Y ×_X X'` over the ORIGINAL `X`) and the graph character
`C = graphCharacter` (`GateAGraphCharacter`), at the ORIGINAL constructed residue of EVERY label `j`:

* `exists_fixed_pointFibre`: the rational square roots `a, b ∈ K_v` of the chart functions at the
  residue (`GateAPointValue.exists_chart_roots`) give a point of the rational tempered fibre of `Ÿ`
  fixed by the WHOLE original point action of `G_K` (`GateAPointFixed.exists_fixed_presFibre`;
  `a, b` are constants, so every `σ ∈ G_K` fixes them);
* `pointSection_mem_doubledSubgroup`: for EVERY tempered endpoint path `η`, the point section
  `σ ↦ η ∘ σ ∘ η⁻¹` fixes the transported point `η(x)` of the generic fibre of `Ÿ`, hence lies in
  `Π_Ÿ` (`mem_presPiYddot_of_fixes`);
* `graphSection_mem_doubledH`: the marked point section of `GateAPointLift` lies in `H`;
* `doubledPointLift`: **the premise `NativeCoverPointLift` for `C = graphCharacter` and
  `H = doubledH`**, at the original residue and its marked path (`P0` for `j = 0`, `P i` for the
  other labels). No containment is assumed and `H ≠ ⊤` in general (`[Π_Y : H] ≤ 2`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Pi1.Orbifold

namespace Iut.SourceFaithful.GateAPointContainment

open NumberField Iut.Anabelian Iut.Anabelian.Genuine TemperedFundamentalGroups
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal ActualOriginalThetaResidueConstruction
open LocalTemperedNativePoint LocalTemperedPathSection
open GateATateModel GateAGraphCharacter GateADoubleOriginal GateAPointFixed GateAPointValue
open GateAPointLift ActualThetaNativeEvaluationBinding

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D) (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
  (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)

/-- The rational evaluation at the ORIGINAL constructed residue of label `j`. -/
abbrev ev : RationalEvaluationPoint h27 D w :=
  nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j)

/-- The doubled cover `Ÿ` as an object of the ORIGINAL tempered cover category. -/
abbrev Yddot :=
  presYddot (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M
    (originalTateForm h27 D htwo w hw z) _ _
    (GateADoubleOriginal.twoTorsion_equation h27 D htwo w hw z)
    (GateADoubleOriginal.twoTorsion_neg h27 D htwo w hw z)
    (nativeAffine h27 D w) (nativeAffine_eq h27 D w)

/-- **A point of the rational tempered fibre of `Ÿ` fixed by the whole original `G_K` action.** -/
theorem exists_fixed_pointFibre :
    ∃ x : (originalPointFibre h27 D w htwo hw z j).obj (Yddot h27 D w htwo hw z),
      ∀ sigma : GK h27 D w,
        (originalPointAction h27 D w htwo hw z j sigma).app _ x = x := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_chart_roots h27 D w htwo hw z j
  letI : Algebra (Base h27 D w) (Closure h27 D w) :=
    (ActualLocalFieldRealization.completionEmbedding
      (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toAlgebra
  letI := pointClosureAlgebra h27 D w (ev h27 D w htwo hw z j)
  letI := basePointClosureTower h27 D w (ev h27 D w htwo hw z j)
  letI := pointBaseAlgebra h27 D w (ev h27 D w htwo hw z j)
  letI := pointBaseClosureTower h27 D w (ev h27 D w htwo hw z j)
  let φ := algebraMap (Base h27 D w) (Closure h27 D w)
  have hev : ∀ r : (nativeAffine h27 D w).R,
      algebraMap (nativeAffine h27 D w).R (Closure h27 D w) r =
        φ ((ev h27 D w htwo hw z j).1 r) := fun _ => rfl
  obtain ⟨x, hx⟩ := exists_fixed_presFibre (localCurve h27 D w).E (localCurve h27 D w).level
    (localCurve h27 D w).M (originalTateForm h27 D htwo w hw z) _ _
    (GateADoubleOriginal.twoTorsion_equation h27 D htwo w hw z)
    (GateADoubleOriginal.twoTorsion_neg h27 D htwo w hw z)
    (nativeAffine h27 D w) (nativeAffine_eq h27 D w)
    (pointValuation h27 D w) (pointValuation_comap h27 D w) (φ a) (φ b)
    (by rw [hev, ← ha, map_pow]) (by rw [hev, ← hb, map_pow]) (by rw [hev, ← hab, map_mul])
  refine ⟨x, fun sigma => ?_⟩
  have key : ∀ y : (originalPointFibre h27 D w htwo hw z j).obj (Yddot h27 D w htwo hw z),
      (originalPointAction h27 D w htwo hw z j sigma).app _ y =
        TempObj.galoisFibre (pointValuation_comap h27 D w) _
          (LocalTemperedRationalPoint.rationalAut (Coordinate h27 D w) (nativeAut h27 D w sigma))
          (LocalTemperedRationalPoint.mem_valuation_iff (BaseValuation h27 D w)
            (pointValuation h27 D w) (pointValuation_comap h27 D w) (nativeAut h27 D w sigma))
          y :=
    fun y => Quotient.inductionOn y fun _ => rfl
  rw [key]
  exact hx _ _ ((nativeAut h27 D w sigma).commutes a) ((nativeAut h27 D w sigma).commutes b)

/-- **Every tempered point section at the original residue lies in `Π_Ÿ`.** -/
theorem pointSection_mem_doubledSubgroup (eta : EndpointPath h27 D w htwo hw z j)
    (sigma : GK h27 D w) :
    pointSection h27 D w htwo hw z j eta sigma ∈ doubledSubgroup h27 D htwo w hw z := by
  obtain ⟨x, hx⟩ := exists_fixed_pointFibre h27 D w htwo hw z j
  have hfix : (pointSection h27 D w htwo hw z j eta sigma).app (Yddot h27 D w htwo hw z)
      (eta.hom.app _ x) = eta.hom.app _ x := by
    change eta.hom.app _ ((originalPointAction h27 D w htwo hw z j sigma).app _
      (eta.inv.app _ (eta.hom.app _ x))) = eta.hom.app _ x
    rw [Iso.hom_inv_id_app_apply, hx]
  exact mem_presPiYddot_of_fixes (localCurve h27 D w).E (localCurve h27 D w).level
    (localCurve h27 D w).M (originalTateForm h27 D htwo w hw z) _ _
    (GateADoubleOriginal.twoTorsion_equation h27 D htwo w hw z)
    (GateADoubleOriginal.twoTorsion_neg h27 D htwo w hw z)
    (nativeAffine h27 D w) (nativeAffine_eq h27 D w)
    (pointSection h27 D w htwo hw z j eta sigma) (eta.hom.app _ x) hfix

/-- **The marked point section lies in the doubled subgroup `H`.** -/
theorem graphSection_mem_doubledH (sigma : GK h27 D w) :
    graphSection h27 D w htwo hw z j (graphCharacter h27 D htwo w hw z) sigma ∈
      doubledH h27 D htwo w hw z :=
  Subgroup.mem_subgroupOf.mpr
    (pointSection_mem_doubledSubgroup h27 D w htwo hw z j (markedPath h27 D w htwo hw z j) sigma)

/-- **Premises `P0` / `P i`**: the native cover point lift for the graph character
`C = graphCharacter` and the canonical doubled subgroup `H = doubledH`, at the ORIGINAL residue of
label `j` and its marked path. -/
def doubledPointLift :
    NativeCoverPointLift h27 D w (ActualConstructedArithmeticProjection.projection h27 D w htwo hw)
      (graphCharacter h27 D htwo w hw z) (doubledH h27 D htwo w hw z) htwo hw z j
      (originalPointResidue h27 D w htwo hw z j) (markedGamma h27 D w htwo hw z j) :=
  nativeCoverPointLift_of_le h27 D w htwo hw z j (graphCharacter h27 D htwo w hw z)
    (doubledH h27 D htwo w hw z) (graphSection_mem_doubledH h27 D w htwo hw z j)

end Iut.SourceFaithful.GateAPointContainment

#print axioms Iut.SourceFaithful.GateAPointContainment.exists_fixed_pointFibre
#print axioms Iut.SourceFaithful.GateAPointContainment.pointSection_mem_doubledSubgroup
#print axioms Iut.SourceFaithful.GateAPointContainment.doubledPointLift
