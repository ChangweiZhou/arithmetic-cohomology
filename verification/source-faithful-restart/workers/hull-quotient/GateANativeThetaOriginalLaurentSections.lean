import GateANativeThetaOriginalLaurentCoefficients
import GateANativeThetaLaurentSectionEvaluation

/-! SOURCE ONLY. Actual pole-cleared coordinate sections in the original
I-adically completed COARSE node xy=r^ell. Both use ONE source scale and the
same pinned parameter. No ring curve relation/model map is assumed here. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalLaurentSections
open NumberField Iut.LocalConstruct FormalSpectrum
open ActualHolomorphicPrimeStrip ActualOriginalThetaQEvaluationPoints ActualNativeTateBase
open GateANativeThetaOriginalLaurentCoefficients GateANativeThetaLaurentSectionEvaluation
open GateANativeThetaLaurentFormalSection
variable (h27 : AffOrbicurve.CanLift27.{0})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hb : Iut.IsBadK D (D.V.sectFin w))

theorem xDecay : ∀ k : ℕ,∃ M : ℕ,∀ n≥M,
    xPlus h27 D htwo w hb n∈(maximalIdeal D (D.V.sectFin w))^k ∧
    xMinus h27 D htwo w hb n∈(maximalIdeal D (D.V.sectFin w))^k := by
  intro k
  obtain ⟨M,hM⟩ := original_coefficients_decay h27 D htwo w hb k
  exact ⟨M,fun n hn => ⟨(hM n hn).1,(hM n hn).2.1⟩⟩

theorem yDecay : ∀ k : ℕ,∃ M : ℕ,∀ n≥M,
    yPlus h27 D htwo w hb n∈(maximalIdeal D (D.V.sectFin w))^k ∧
    yMinus h27 D htwo w hb n∈(maximalIdeal D (D.V.sectFin w))^k := by
  intro k
  obtain ⟨M,hM⟩ := original_coefficients_decay h27 D htwo w hb k
  exact ⟨M,fun n hn => ⟨(hM n hn).2.2.1,(hM n hn).2.2.2⟩⟩

def xSeries : RestrictedPowerSeries (Integers D (D.V.sectFin w))
    (maximalIdeal D (D.V.sectFin w)) 2 :=
  completedSection _ _ (maximalIdeal D (D.V.sectFin w)).fg_of_isNoetherianRing
    (xPlus h27 D htwo w hb) (xMinus h27 D htwo w hb) (xDecay h27 D htwo w hb)

def ySeries : RestrictedPowerSeries (Integers D (D.V.sectFin w))
    (maximalIdeal D (D.V.sectFin w)) 2 :=
  completedSection _ _ (maximalIdeal D (D.V.sectFin w)).fg_of_isNoetherianRing
    (yPlus h27 D htwo w hb) (yMinus h27 D htwo w hb) (yDecay h27 D htwo w hb)

/-- The literal formal coarse source, not a root-value chart chosen at a mark. -/
def nodeX : annulusAlgebra (Integers D (D.V.sectFin w))
    (maximalIdeal D (D.V.sectFin w)) ((parameter D (D.V.sectFin w) htwo hb)^D.ℓ) :=
  annulusMk _ _ _ (xSeries h27 D htwo w hb)

def nodeY : annulusAlgebra (Integers D (D.V.sectFin w))
    (maximalIdeal D (D.V.sectFin w)) ((parameter D (D.V.sectFin w) htwo hb)^D.ℓ) :=
  annulusMk _ _ _ (ySeries h27 D htwo w hb)

/-- Both actual completed sections have explicit finite-polynomial approximants. -/
theorem xSeries_spec (k : ℕ) :
    completedPartial _ _ (xPlus h27 D htwo w hb) (xMinus h27 D htwo w hb)
      (xDecay h27 D htwo w hb) k-xSeries h27 D htwo w hb ∈
      (RestrictedPowerSeries.idealOfDefinition (Integers D (D.V.sectFin w))
        (maximalIdeal D (D.V.sectFin w)) 2)^k :=
  completedSection_spec _ _ (maximalIdeal D (D.V.sectFin w)).fg_of_isNoetherianRing
    (xPlus h27 D htwo w hb) (xMinus h27 D htwo w hb) (xDecay h27 D htwo w hb) k

theorem ySeries_spec (k : ℕ) :
    completedPartial _ _ (yPlus h27 D htwo w hb) (yMinus h27 D htwo w hb)
      (yDecay h27 D htwo w hb) k-ySeries h27 D htwo w hb ∈
      (RestrictedPowerSeries.idealOfDefinition (Integers D (D.V.sectFin w))
        (maximalIdeal D (D.V.sectFin w)) 2)^k :=
  completedSection_spec _ _ (maximalIdeal D (D.V.sectFin w)).fg_of_isNoetherianRing
    (yPlus h27 D htwo w hb) (yMinus h27 D htwo w hb) (yDecay h27 D htwo w hb) k

end Iut.SourceFaithful.GateANativeThetaOriginalLaurentSections
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentSections.xDecay
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentSections.yDecay
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentSections.xSeries
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentSections.ySeries
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentSections.nodeX
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentSections.nodeY
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentSections.xSeries_spec
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentSections.ySeries_spec
