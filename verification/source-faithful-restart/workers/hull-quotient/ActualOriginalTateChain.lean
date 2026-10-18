import ActualNativeTateBase
import FormalSchemes.TateChainInvGlue

/-!
# The actual original Tate chain on the genuine adic integer base

EtTh§1pp10-13,16-17 uses the infinite chain of formal nodes and its
normalized root-parameter chains. This module instantiates the genuine
inversion-glued formal scheme on the ORIGINAL selected completion integer
ring, with its proved original maximal-ideal-adic topology. It preserves
both the actual Tate parameter q_X and its prescribed 2ell-th root.

This is the formal-chain construction. The logarithmic cusp marking,
relation to the ORIGINAL tempered curve, normalized covers over K_N/J_N,
L_N, theta sections and Kummer torsors remain separate source bindings.
In particular no period-q² two-chart quotient is identified with E_q.

Compile ONLY in the isolated corrected inversion-chain vendor context.
Do not import old primary FormalSchemes precursor-node modules here.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalTateChain
open NumberField Iut.LocalConstruct AlgebraicGeometry CategoryTheory
open ActualNativeTateBase
variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (w : FinitePlace D.Kt)
variable (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- The native topology and completeness on the ORIGINAL true integer ring supply the adic base. -/
instance originalBaseAdic : IsAdicRing (maximalIdeal D w) where
  toIsAdicComplete := integersAdicComplete D w
  isAdic := integers_isAdic D w

/-- The genuine original Tate parameter itself, not its square or an unmarked scalar. -/
def tateParameter : Integers D w :=
  ⟨(D.tate.S w hw).t.q,(mem_integers_iff D w _).mpr (D.tate.S w hw).t.norm_lt_one.le⟩

/-- The original Tate parameter lies in the proved ideal of definition. -/
theorem tateParameter_mem : tateParameter D w hw ∈ maximalIdeal D w := by
  apply (Valuation.mem_maximalIdeal_iff (K := Iut.completionAt D.Kt w)
    (v := (Valued.v : Valuation (Iut.completionAt D.Kt w) (WithZero (Multiplicative ℤ))))).mpr
  exact (Valued.toNormedField.norm_lt_one_iff (Γ₀ := WithZero (Multiplicative ℤ))).mp
    (D.tate.S w hw).t.norm_lt_one

/-- The normalization relation is the literal one supplied by the original Tate uniformization. -/
theorem parameter_pow : parameter D w htwo hw ^ (2*D.ℓ) = tateParameter D w hw := by
  apply Subtype.ext
  exact Iut.qrootOf_spec D htwo hw

/-- Actual infinite formal Tate chain of period parameter q_X on the ORIGINAL integer base. -/
def originalChain : FormalScheme.{u} :=
  tateChainInv (Integers D w) (maximalIdeal D w) (tateParameter D w hw)
    (tateParameter_mem D w hw) (maximalIdeal_fg D w)

/-- The genuine prescribed root-parameter chain, before claiming a source normalized-cover map. -/
def rootChain : FormalScheme.{u} :=
  tateChainInv (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
    (parameter_mem D w htwo hw) (maximalIdeal_fg D w)

/-- The actual structural map of the source-parameter chain to the ORIGINAL formal integer base. -/
def originalChainStructMap : (originalChain D w hw).toLocallyRingedSpace ⟶
    FormalSpectrum.locallyRingedSpaceObj (maximalIdeal D w) :=
  tateChainInvStructMap (Integers D w) (maximalIdeal D w) (tateParameter D w hw)
    (tateParameter_mem D w hw) (maximalIdeal_fg D w)

/-- The actual structural map of the prescribed root-parameter chain over the same native base. -/
def rootChainStructMap : (rootChain D w htwo hw).toLocallyRingedSpace ⟶
    FormalSpectrum.locallyRingedSpaceObj (maximalIdeal D w) :=
  tateChainInvStructMap (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
    (parameter_mem D w htwo hw) (maximalIdeal_fg D w)

/-- The actual open formal-node chart at each original integer index. -/
def rootChart (i : ULift.{u} ℤ) :=
  (tateChainInvFormalGlueData (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
    (parameter_mem D w htwo hw) (maximalIdeal_fg D w)).ι i

/-- Each genuine formal chart is an open immersion. -/
instance rootChart_open (i : ULift.{u} ℤ) :
    LocallyRingedSpace.IsOpenImmersion (rootChart D w htwo hw i) := by
  unfold rootChart
  infer_instance

/-- The ORIGINAL root-parameter chain is covered by these genuine integer-indexed formal nodes. -/
theorem rootChart_cover (x : (rootChain D w htwo hw).toLocallyRingedSpace) :
    ∃ i y, (rootChart D w htwo hw i).base y = x :=
  (tateChainInvFormalGlueData (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
    (parameter_mem D w htwo hw) (maximalIdeal_fg D w)).ι_jointly_surjective x

end Iut.SourceFaithful.ActualOriginalTateChain


-- Declaration-local axiom audit, including the reused genuine gluer.
#print axioms AlgebraicGeometry.tateChainInv
#print axioms AlgebraicGeometry.tateChainInvStructMap
#print axioms Iut.SourceFaithful.ActualOriginalTateChain.originalBaseAdic
#print axioms Iut.SourceFaithful.ActualOriginalTateChain.tateParameter
#print axioms Iut.SourceFaithful.ActualOriginalTateChain.tateParameter_mem
#print axioms Iut.SourceFaithful.ActualOriginalTateChain.parameter_pow
#print axioms Iut.SourceFaithful.ActualOriginalTateChain.originalChain
#print axioms Iut.SourceFaithful.ActualOriginalTateChain.rootChain
#print axioms Iut.SourceFaithful.ActualOriginalTateChain.originalChainStructMap
#print axioms Iut.SourceFaithful.ActualOriginalTateChain.rootChainStructMap
#print axioms Iut.SourceFaithful.ActualOriginalTateChain.rootChart
#print axioms Iut.SourceFaithful.ActualOriginalTateChain.rootChart_open
#print axioms Iut.SourceFaithful.ActualOriginalTateChain.rootChart_cover
