import GateAFiniteThetaGeneralPowerCoordinates

/-! SOURCE ONLY: coefficient-faithfulness for the actual power pullback. These
are necessary for the ORIGINAL rational map's function-field embedding, not an
assumed nonconstant map or an invariant-field/source comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaPowerFaithfulness
open TateCurvesTheta
open GateAFiniteThetaCoordinateEvaluation GateAFiniteThetaCoordinateSpan
open GateAFiniteThetaPowerCoordinates GateAFiniteThetaGeneralPowerCoordinates
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- The actual normalized coefficient section is determined on its full
original cusp complement, using the pinned proved Laurent uniqueness theorem. -/
theorem normalizedEvaluation_injective (C : TateParameter K) (k : ℕ) :
    Function.Injective (normalizedEvaluation C k) := by
  intro a b hab
  apply Subtype.ext
  apply C.laurent_ext_off_orbit a.2.summable b.2.summable
  intro u hu
  have he := congrFun hab (show OffOrbit C from ⟨u,hu⟩)
  change (∑' j : ℤ, a.1 j*(u : K)^j)/C.theta (-u)^k =
    (∑' j : ℤ, b.1 j*(u : K)^j)/C.theta (-u)^k at he
  exact (div_left_inj' (pow_ne_zero _ (C.theta_neg_ne_zero hu))).mp he

/-- Sparse exponent substitution preserves every actual coefficient. -/
theorem powerPullback_injective (m : ℕ) (hm : 0 < m) :
    Function.Injective (fun a : ℤ → K => powerPullback a m) := by
  intro a b hab
  funext j
  have he := congrFun hab (GateAFiniteThetaSourcePower.dilate m j)
  simpa only [powerPullback_at a m hm,powerPullback_at b m hm] using he

/-- Distinct actual even-weight target sections stay distinct after the
original power pullback and actual source normalized coordinate evaluation. -/
theorem evaluated_pullback_injective (T C : TateParameter K) (m : ℕ)
    (hm : 0 < m) (hroot : C.q^m=T.q) (r : ℕ) :
    Function.Injective (fun a : Space T (2*r) =>
      normalizedEvaluation C (m*(2*r))
        (pullbackEvenSection T C m hm hroot r a.1 a.2)) := by
  intro a b hab
  have hs := normalizedEvaluation_injective C (m*(2*r)) hab
  have hc := congrArg Subtype.val hs
  change powerPullback a.1 m = powerPullback b.1 m at hc
  apply Subtype.ext
  exact powerPullback_injective m hm hc

end Iut.SourceFaithful.GateAFiniteThetaPowerFaithfulness
#print axioms Iut.SourceFaithful.GateAFiniteThetaPowerFaithfulness.normalizedEvaluation_injective
#print axioms Iut.SourceFaithful.GateAFiniteThetaPowerFaithfulness.powerPullback_injective
#print axioms Iut.SourceFaithful.GateAFiniteThetaPowerFaithfulness.evaluated_pullback_injective
