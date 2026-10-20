import SourceThetaDataCarrier
import ActualEtThJointSourceInterface
import ActualThetaRelativeRestriction
import ActualOriginalThetaResiduePaths
import ActualOriginalThetaQEvaluationAnalytic

/-!
# The exact native geometric evaluation gate

Conditional native consumer of the exported genuine residue/path construction.
This constructs no canonical source witness; the exact earlier input is explicit.
The H lift below is tied to the ACTUAL marked normalization residue and
ALL finite-etale cover fiber path. It is not an arbitrary GK splitting.
Its arithmetic square requires actual constant-cover compatibility.

A finite-etale commuting square alone does not assert that its H lift
has the ORIGINAL doubled-cover/Tate branch mark Udd_j. That exact earlier
geometric identification remains required before claiming the source
evaluation predicate for a particular lift.

The source signed theta section already subtracts raw ell-root eta.
Normalization compares j against j=0 BEFORE forgetting the single constant
unit ambiguity. The final predicate states genuine earlier EtTh1.4(iii), IUTII
Cor1.12(ii)/Cor2.8(i),(ii)/Remark2.5.1(i) NATIVE evaluation content only; it asserts no witness and no III3.12/SHE/
xi-f approximation or all-log simultaneous comparison. In particular,
the j=1 q identification is within the SAME holomorphic structure; it is
not a Theta-link identification and supplies neither the final universal
upper bound E1 nor the one-sided epsilon lower-approach requirement E2.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualThetaNativeEvaluationBinding
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaSectionExtension
open ActualThetaCoverEta ActualNativeKummerTwist ActualLocalFieldRealization
open ActualInitialThetaGaussianPilot ActualOriginalThetaQEvaluationPoints
open ActualOriginalThetaResidueLocal ActualOriginalThetaResiduePaths
open ActualOriginalThetaQEvaluationAnalytic
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)
variable (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
variable (H : Subgroup (PiY h27 D w C))
variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)

/-- The literal H inclusion followed by the ORIGINAL tempered-to-etale map. -/
def nativeCoverEtale : H →* PiEtale h27 D w :=
  (tempToEtale h27 D w).comp (C.character.ker.subtype.comp H.subtype)

/-- Actual H lift of the REAL residue/path-derived geometric decomposition.
Existence is exact earlier point-in-Ydouble content, not asserted here.
The last equality is the marked constant-cover/arithmetic compatibility gate. -/
def NativeCoverPointLift
    (S : OriginalPointResidue h27 D w htwo hw z j)
    (gamma : GeometricPath h27 D w htwo hw z j S) :=
  {s : GK h27 D w →* H // Continuous s ∧
    (nativeCoverEtale h27 D w C H).comp s =
      etaleDecomposition h27 D w htwo hw z j S gamma ∧
    (A.etaleProjection h27 D w).comp
      (etaleDecomposition h27 D w htwo hw z j S gamma) = MonoidHom.id _}

/-- The genuine lift is an arithmetic section BECAUSE both actual geometric squares commute. -/
theorem nativeCoverPoint_arithmetic
    (S : OriginalPointResidue h27 D w htwo hw z j)
    (gamma : GeometricPath h27 D w htwo hw z j S)
    (P : NativeCoverPointLift h27 D w A C H htwo hw z j S gamma)
    (sigma : GK h27 D w) :
    arithmetic h27 D w A (P.1 sigma).1.1 = sigma := by
  have hp := congrArg (fun f : GK h27 D w →* PiEtale h27 D w =>
    A.etaleProjection h27 D w (f sigma)) P.2.2.1
  have ha := congrArg (fun f : GK h27 D w →* GK h27 D w => f sigma) P.2.2.2
  exact hp.trans ha

/-- Under the genuine earlier tempered inclusion, the actual geometric square pins the lift.
The injectivity premise is a separate standard earlier statement, not a comparison bound. -/
theorem nativeCoverPoint_unique
    (hinj : Function.Injective (tempToEtale h27 D w))
    (S : OriginalPointResidue h27 D w htwo hw z j)
    (gamma : GeometricPath h27 D w htwo hw z j S)
    (P Q : NativeCoverPointLift h27 D w A C H htwo hw z j S gamma) : P = Q := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro sigma
  apply Subtype.ext
  apply Subtype.ext
  apply hinj
  exact congrArg (fun f : GK h27 D w →* PiEtale h27 D w => f sigma)
    (P.2.2.1.trans Q.2.2.1.symm)

variable (S : OriginalPointResidue h27 D w htwo hw z j)
variable (gamma : GeometricPath h27 D w htwo hw z j S)
variable (P : NativeCoverPointLift h27 D w A C H htwo hw z j S gamma)

/-- True coefficient of the already SIGNED source section at the actual geometric point. -/
def signedEvaluation (N : ℕ) (eta : CoverMuCocycle h27 D w A C H N) :
    GK h27 D w → Mu h27 D w N := fun sigma => (eta.value (P.1 sigma))⁻¹

/-- The actual geometric evaluation retains its native topology. -/
theorem signedEvaluation_continuous (N : ℕ) (eta : CoverMuCocycle h27 D w A C H N) :
    Continuous (signedEvaluation h27 D w A C H htwo hw z j S gamma P N eta) :=
  (eta.continuous_value.comp P.2.1).inv

/-- Actual arithmetic point compatibility derives the Galois cocycle law. -/
theorem signedEvaluation_cocycle (N : ℕ) (eta : CoverMuCocycle h27 D w A C H N)
    (sigma tau : GK h27 D w) :
    signedEvaluation h27 D w A C H htwo hw z j S gamma P N eta (sigma*tau) =
      galoisMu h27 D w N sigma
        (signedEvaluation h27 D w A C H htwo hw z j S gamma P N eta tau) *
      signedEvaluation h27 D w A C H htwo hw z j S gamma P N eta sigma := by
  dsimp only [signedEvaluation]
  rw [map_mul,eta.cocycle,mul_inv,map_inv,
    nativeCoverPoint_arithmetic h27 D w A C H htwo hw z j S gamma P]

/-- Exact cancellation of the common arithmetic eta ambiguity at the REAL point sections.
This applies only after their genuine residue/path and arithmetic squares are bound. -/
theorem relative_signedEvaluation_eq
    (S0 : OriginalPointResidue h27 D w htwo hw z 0)
    (gamma0 : GeometricPath h27 D w htwo hw z 0 S0)
    (P0 : NativeCoverPointLift h27 D w A C H htwo hw z 0 S0 gamma0)
    (N : ℕ) (c d : CoverMuCocycle h27 D w A C H N)
    (hgeo : ActualThetaRelativeRestriction.SameGeometricRestriction h27 D w A C H N c d)
    (sigma : GK h27 D w) :
    signedEvaluation h27 D w A C H htwo hw z j S gamma P N c sigma /
      signedEvaluation h27 D w A C H htwo hw z 0 S0 gamma0 P0 N c sigma =
    signedEvaluation h27 D w A C H htwo hw z j S gamma P N d sigma /
      signedEvaluation h27 D w A C H htwo hw z 0 S0 gamma0 P0 N d sigma := by
  apply ActualThetaRelativeRestriction.signed_ratio_eq_of_arithmetic_eq
    h27 D w A C H N c d hgeo
  exact (nativeCoverPoint_arithmetic h27 D w A C H htwo hw z j S gamma P sigma).trans
    (nativeCoverPoint_arithmetic h27 D w A C H htwo hw z 0 S0 gamma0 P0 sigma).symm

/-- Actual completion units enter their OWN native completion image, before taking Kummer roots. -/
local instance nativePadicAlgebra : Algebra ℚ_[ActualNonarchPrimeStrip.prime D w]
    (Iut.completionAt D.Kt (D.V.sectFin w)) :=
  Iut.LocalConstruct.padicAlgebra (ActualNonarchPrimeStrip.primeFact D w).out

/-- Literal unit embedding used by the genuine native Kummer map. -/
def nativeCompletionValue (a : (K h27 D w)ˣ) :
    (ActualNonarchPrimeStrip.localField D w)ˣ :=
  Units.map (completionImageEquiv (ActualNonarchPrimeStrip.prime D w)
    (D.V.sectFin w)).toRingEquiv.toMonoidHom a

/-- The exact relative allN Kummer class identity at the SAME original geometric point.
This is a native cohomological statement, not a numerical or all-log approximation claim. -/
def IsRelativeNativeKummerValueAt
    (S0 : OriginalPointResidue h27 D w htwo hw z 0)
    (gamma0 : GeometricPath h27 D w htwo hw z 0 S0)
    (P0 : NativeCoverPointLift h27 D w A C H htwo hw z 0 S0 gamma0)
    (E : CompatibleCoverEtaSystem h27 D w A C H)
    (a : (K h27 D w)ˣ) : Prop :=
  ∀ N : ℕ+, ∃ (r : (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ)
    (hr : r^(N : ℕ) = nativeUnit h27 D w (nativeCompletionValue h27 D w a))
    (b : Mu h27 D w N),
    ∀ sigma : GK h27 D w,
      signedEvaluation h27 D w A C H htwo hw z j S gamma P N (E.eta N) sigma /
        signedEvaluation h27 D w A C H htwo hw z 0 S0 gamma0 P0 N (E.eta N) sigma =
      galoisMu h27 D w N sigma b / b *
        kummerValue h27 D w N (nativeCompletionValue h27 D w a) r hr sigma

/-- Exact earlier EtTh1.4(iii) and IUTII Cor1.12(ii), Cor2.8(i),(ii),
Remark2.5.1(i) normalized NATIVE evaluation signature.
ONE a is shared by ALL N; genuine roots/coboundaries stay in the true muN.
Actual residues/ALL-cover paths and the original H-Tate branch mark must
be identified before asserting this predicate. Marginal membership is
NOT used to replace the original correlated Gaussian family. -/
def HasNativeThetaEvaluationAt
    (S0 : OriginalPointResidue h27 D w htwo hw z 0)
    (gamma0 : GeometricPath h27 D w htwo hw z 0 S0)
    (P0 : NativeCoverPointLift h27 D w A C H htwo hw z 0 S0 gamma0)
    (E : CompatibleCoverEtaSystem h27 D w A C H)
    (tau : (K h27 D w)ˣ) (_htau : tau^2 = -1) : Prop :=
  ∃ a : (K h27 D w)ˣ,
    a ∈ standardInverseEllValues h27 D htwo w hw z tau j ∧
    IsRelativeNativeKummerValueAt h27 D w A C H htwo hw z j S gamma P S0 gamma0 P0 E a

/-- CONDITIONAL native source-to-q conclusion: once the exact earlier geometric
EtTh/IUTII evaluation is bound, the single ALL-N Kummer value is one ACTUAL
original q-pilot root in the SAME holomorphic structure. This is NOT a
Theta-link identification, E1 upper bound, or E2 epsilon lower approach. -/
theorem firstEvaluation_native_q_class
    (hb : Iut.IsBadK D (D.V.sectFin w))
    (S1 : OriginalPointResidue h27 D w htwo hw z 1)
    (gamma1 : GeometricPath h27 D w htwo hw z 1 S1)
    (P1 : NativeCoverPointLift h27 D w A C H htwo hw z 1 S1 gamma1)
    (S0 : OriginalPointResidue h27 D w htwo hw z 0)
    (gamma0 : GeometricPath h27 D w htwo hw z 0 S0)
    (P0 : NativeCoverPointLift h27 D w A C H htwo hw z 0 S0 gamma0)
    (E : CompatibleCoverEtaSystem h27 D w A C H)
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)
    (hEval : HasNativeThetaEvaluationAt h27 D w A C H htwo hw z 1
      S1 gamma1 P1 S0 gamma0 P0 E tau htau) :
    ∃ q : rootFiber D htwo (D.V.sectFin w),
      IsRelativeNativeKummerValueAt h27 D w A C H htwo hw z 1 S1 gamma1 P1
        S0 gamma0 P0 E q.val := by
  obtain ⟨a,ha,hKummer⟩ := hEval
  exact ⟨⟨a,(first_value_iff_rootFiber h27 D htwo w hw hb z tau htau a).mp ha⟩,hKummer⟩

/-- SAME allN native value survives a change of source class with the SAME geometric restriction.
This is a proved ambiguity cancellation, not an assumed canonical eta identity. -/
theorem relativeNativeKummerValue_transfer
    (S0 : OriginalPointResidue h27 D w htwo hw z 0)
    (gamma0 : GeometricPath h27 D w htwo hw z 0 S0)
    (P0 : NativeCoverPointLift h27 D w A C H htwo hw z 0 S0 gamma0)
    (E F : CompatibleCoverEtaSystem h27 D w A C H)
    (hgeo : ∀ N : ℕ+, ActualThetaRelativeRestriction.SameGeometricRestriction
      h27 D w A C H N (E.eta N) (F.eta N))
    (a : (K h27 D w)ˣ)
    (hValue : IsRelativeNativeKummerValueAt h27 D w A C H htwo hw z j
      S gamma P S0 gamma0 P0 E a) :
    IsRelativeNativeKummerValueAt h27 D w A C H htwo hw z j
      S gamma P S0 gamma0 P0 F a := by
  intro N
  obtain ⟨r,hr,b,hb⟩ := hValue N
  refine ⟨r,hr,b,fun sigma => ?_⟩
  rw [← relative_signedEvaluation_eq h27 D w A C H htwo hw z j S gamma P
    S0 gamma0 P0 N (E.eta N) (F.eta N) (hgeo N) sigma]
  exact hb sigma

end Iut.SourceFaithful.ActualThetaNativeEvaluationBinding

-- Exhaustive scoped named declaration audit.
#print axioms Iut.SourceFaithful.ActualThetaNativeEvaluationBinding.nativeCoverEtale
#print axioms Iut.SourceFaithful.ActualThetaNativeEvaluationBinding.NativeCoverPointLift
#print axioms Iut.SourceFaithful.ActualThetaNativeEvaluationBinding.nativeCoverPoint_arithmetic
#print axioms Iut.SourceFaithful.ActualThetaNativeEvaluationBinding.nativeCoverPoint_unique
#print axioms Iut.SourceFaithful.ActualThetaNativeEvaluationBinding.signedEvaluation
#print axioms Iut.SourceFaithful.ActualThetaNativeEvaluationBinding.signedEvaluation_continuous
#print axioms Iut.SourceFaithful.ActualThetaNativeEvaluationBinding.signedEvaluation_cocycle
#print axioms Iut.SourceFaithful.ActualThetaNativeEvaluationBinding.relative_signedEvaluation_eq
#print axioms Iut.SourceFaithful.ActualThetaNativeEvaluationBinding.nativePadicAlgebra
#print axioms Iut.SourceFaithful.ActualThetaNativeEvaluationBinding.nativeCompletionValue
#print axioms Iut.SourceFaithful.ActualThetaNativeEvaluationBinding.IsRelativeNativeKummerValueAt
#print axioms Iut.SourceFaithful.ActualThetaNativeEvaluationBinding.HasNativeThetaEvaluationAt
#print axioms Iut.SourceFaithful.ActualThetaNativeEvaluationBinding.firstEvaluation_native_q_class
#print axioms Iut.SourceFaithful.ActualThetaNativeEvaluationBinding.relativeNativeKummerValue_transfer
