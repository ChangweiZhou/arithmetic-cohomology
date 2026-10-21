import ActualThetaNativeEvaluationBinding

/-!
# Zero normalization on the SAME original cover and marked point

The actual zero residue/path/H-lift gives an arithmetic retraction of H.
Dividing a cover cocycle by its pullback along that retraction constructs
a zero-normalized cocycle. This keeps the whole geometric restriction and
all positive-N transitions, and its signed value at any other actual marked
point is exactly the old j/0 ratio.

This is a normalization construction on supplied original data. It does not
construct the canonical graph, doubled cover, eta, or Udd branch, and does
not identify a supplied eta with the EtTh theta trivializations. In particular
no HasNativeThetaEvaluationAt premise or conclusion is used here.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.LocalSourceBindingZeroNormalization
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaCoverEta
open ActualThetaRelativeRestriction ActualThetaNativeEvaluationBinding
open ActualInitialThetaGaussianPilot ActualOriginalThetaResidueLocal ActualOriginalThetaResiduePaths

variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (w : Index h27 D)
variable (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
variable (H : Subgroup (PiY h27 D w C))
variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w))
variable (S0 : OriginalPointResidue h27 D w htwo hw z 0)
variable (gamma0 : GeometricPath h27 D w htwo hw z 0 S0)
variable (P0 : NativeCoverPointLift h27 D w A C H htwo hw z 0 S0 gamma0)

/-- Retraction through the SAME actual zero point and native arithmetic map. -/
def zeroRetraction : H →* H :=
  P0.1.comp (coverArithmetic h27 D w A C H)

/-- The genuine zero lift preserves the actual arithmetic label of every element. -/
theorem zeroRetraction_arithmetic (g : H) :
    arithmetic h27 D w A
        (zeroRetraction h27 D w A C H htwo hw z S0 gamma0 P0 g).1.1 =
      arithmetic h27 D w A g.1.1 :=
  nativeCoverPoint_arithmetic h27 D w A C H htwo hw z 0 S0 gamma0 P0
    (coverArithmetic h27 D w A C H g)

/-- Topology is inherited from the original H and native GK, not replaced. -/
theorem zeroRetraction_continuous :
    Continuous (zeroRetraction h27 D w A C H htwo hw z S0 gamma0 P0) :=
  P0.2.1.comp (((arithmetic_continuous h27 D w A).comp continuous_subtype_val).comp
    continuous_subtype_val)

/-- Construct the normalized cocycle on the SAME H and genuine coefficient roots. -/
def zeroNormalize (N : ℕ) (c : CoverMuCocycle h27 D w A C H N) :
    CoverMuCocycle h27 D w A C H N where
  value g := c.value g /
    c.value (zeroRetraction h27 D w A C H htwo hw z S0 gamma0 P0 g)
  continuous_value := c.continuous_value.div'
    (c.continuous_value.comp
      (zeroRetraction_continuous h27 D w A C H htwo hw z S0 gamma0 P0))
  cocycle g t := by
    change c.value (g*t) /
        c.value (zeroRetraction h27 D w A C H htwo hw z S0 gamma0 P0 (g*t)) = _
    rw [map_mul,c.cocycle,c.cocycle,
      zeroRetraction_arithmetic h27 D w A C H htwo hw z S0 gamma0 P0,map_div]
    symm
    exact div_mul_div_comm _ _ _ _

/-- The normalized class has the literal identity value at the marked zero lift. -/
theorem zeroNormalize_at_zero (N : ℕ) (c : CoverMuCocycle h27 D w A C H N)
    (sigma : GK h27 D w) :
    (zeroNormalize h27 D w A C H htwo hw z S0 gamma0 P0 N c).value (P0.1 sigma) = 1 := by
  change c.value (P0.1 sigma) /
    c.value (P0.1 (coverArithmetic h27 D w A C H (P0.1 sigma))) = 1
  have hs : coverArithmetic h27 D w A C H (P0.1 sigma) = sigma :=
    nativeCoverPoint_arithmetic h27 D w A C H htwo hw z 0 S0 gamma0 P0 sigma
  rw [hs,div_self']

/-- Normalization leaves the WHOLE actual geometric restriction unchanged. -/
theorem zeroNormalize_geometry (N : ℕ) (c : CoverMuCocycle h27 D w A C H N) :
    SameGeometricRestriction h27 D w A C H N
      (zeroNormalize h27 D w A C H htwo hw z S0 gamma0 P0 N c) c := by
  intro g
  change c.value g.1 /
    c.value (P0.1 (coverArithmetic h27 D w A C H g.1)) = c.value g.1
  have hg : coverArithmetic h27 D w A C H g.1 = 1 := g.2
  rw [hg,map_one,coverCocycle_one,div_one]

/-- The SAME zero lift normalizes one coherent eta family at every positive N. -/
def zeroNormalizeSystem (E : CompatibleCoverEtaSystem h27 D w A C H) :
    CompatibleCoverEtaSystem h27 D w A C H where
  eta N := zeroNormalize h27 D w A C H htwo hw z S0 gamma0 P0 N (E.eta N)
  compatible N k g := by
    change (((E.eta (N*k)).value g).1 /
      ((E.eta (N*k)).value
        (zeroRetraction h27 D w A C H htwo hw z S0 gamma0 P0 g)).1) ^ (k : ℕ) =
      ((E.eta N).value g).1 /
        ((E.eta N).value
          (zeroRetraction h27 D w A C H htwo hw z S0 gamma0 P0 g)).1
    rw [div_pow,E.compatible,E.compatible]

/-- The normalized SIGNED evaluation is the original j/0 ratio, with one inversion. -/
theorem signedEvaluation_zeroNormalize (j : ℕ)
    (S : OriginalPointResidue h27 D w htwo hw z j)
    (gamma : GeometricPath h27 D w htwo hw z j S)
    (P : NativeCoverPointLift h27 D w A C H htwo hw z j S gamma)
    (N : ℕ) (c : CoverMuCocycle h27 D w A C H N) (sigma : GK h27 D w) :
    signedEvaluation h27 D w A C H htwo hw z j S gamma P N
        (zeroNormalize h27 D w A C H htwo hw z S0 gamma0 P0 N c) sigma =
      signedEvaluation h27 D w A C H htwo hw z j S gamma P N c sigma /
        signedEvaluation h27 D w A C H htwo hw z 0 S0 gamma0 P0 N c sigma := by
  change (c.value (P.1 sigma) /
      c.value (P0.1 (coverArithmetic h27 D w A C H (P.1 sigma))))⁻¹ =
    (c.value (P.1 sigma))⁻¹ / (c.value (P0.1 sigma))⁻¹
  have hs : coverArithmetic h27 D w A C H (P.1 sigma) = sigma :=
    nativeCoverPoint_arithmetic h27 D w A C H htwo hw z j S gamma P sigma
  rw [hs,inv_div']

/-- Whole geometric agreement gives EXACT equal normalized representatives.
No claim is made that DeltaTheta agreement alone supplies this premise. -/
theorem zeroNormalize_value_eq_of_geometry (N : ℕ)
    (c d : CoverMuCocycle h27 D w A C H N)
    (hgeo : SameGeometricRestriction h27 D w A C H N c d) (g : H) :
    (zeroNormalize h27 D w A C H htwo hw z S0 gamma0 P0 N c).value g =
      (zeroNormalize h27 D w A C H htwo hw z S0 gamma0 P0 N d).value g := by
  have hr : coverArithmetic h27 D w A C H g =
      coverArithmetic h27 D w A C H
        (zeroRetraction h27 D w A C H htwo hw z S0 gamma0 P0 g) :=
    (zeroRetraction_arithmetic h27 D w A C H htwo hw z S0 gamma0 P0 g).symm
  have he := ratio_eq_of_arithmetic_eq h27 D w A C H N c d hgeo g
    (zeroRetraction h27 D w A C H htwo hw z S0 gamma0 P0 g) hr
  exact (div_eq_div_iff_div_eq_div).mp he

end Iut.SourceFaithful.LocalSourceBindingZeroNormalization

#print axioms Iut.SourceFaithful.LocalSourceBindingZeroNormalization.zeroRetraction
#print axioms Iut.SourceFaithful.LocalSourceBindingZeroNormalization.zeroRetraction_arithmetic
#print axioms Iut.SourceFaithful.LocalSourceBindingZeroNormalization.zeroRetraction_continuous
#print axioms Iut.SourceFaithful.LocalSourceBindingZeroNormalization.zeroNormalize
#print axioms Iut.SourceFaithful.LocalSourceBindingZeroNormalization.zeroNormalize_at_zero
#print axioms Iut.SourceFaithful.LocalSourceBindingZeroNormalization.zeroNormalize_geometry
#print axioms Iut.SourceFaithful.LocalSourceBindingZeroNormalization.zeroNormalizeSystem
#print axioms Iut.SourceFaithful.LocalSourceBindingZeroNormalization.signedEvaluation_zeroNormalize
#print axioms Iut.SourceFaithful.LocalSourceBindingZeroNormalization.zeroNormalize_value_eq_of_geometry
