module

public import RequestProject.DRR.Divisor.OriginalSupportedS6H0Splitting
public import RequestProject.DRR.Divisor.OriginalTwoStageFiniteAugmentations
public import RequestProject.DRR.InsertionMaps.ExtensionSequence

/-!
# The ORIGINAL two-stage finite S6 tower has a STRICT total H0 quotient exact row

Fix the genuine original staged E/F finite projective extension tower
M_A -> M_B -> M_D with its ACTUAL off-diagonal finiteExt differentials.
The previous module supplies an O_K-linear splitting of the ORIGINAL
global supported H0 filtration
  H0(Q_E(N(-F))) -> H0(Q_EF(N)) -> H0(Q_F(N)).

At the finite projective term level the published extension producer
has ACTUAL coordinates
  M_B.P0 = M_A.P0 × H0_S6(Q_E(N(-F))),
  M_D.P0 = M_B.P0 × H0_S6(Q_F(N)),
  M_B.P1 = M_D.P1 = M_A.P1.

We now form a TOTAL degree-zero quotient map from M_D.P0 to the
ORIGINAL integral H0_S6(Q_EF) by first taking the true two finite
quotient coordinates, then applying the geometric H0 splitting.
It is SURJECTIVE and its KERNEL is precisely the original finite
double-kernel injection M_A.P0 -> M_D.P0. This is proved on
the actual product coordinates; no raw Cech-cochain finiteness.

Degree one is the IDENTITY M_A.P1 -> M_D.P1 with zero total
quotient term, so the full original off-diagonal differential
survives in the middle finite model. The genuine existing
two-stage finite chain injection provides the differential square.

The result is an ACTUAL `ExactTwoTerm` of finite projective
modules
   M_A -> M_D -> [H0_S6(Q_EF) -> 0],
which is also an explicit graded-model candidate for the
total original double Cartier insertion.

IMPORTANT STOP LINE: This is a *chosen geometric-H0 splitting* of
the finite tower's termwise quotient. Its quotient projection
has not yet been identified up to homotopy with the independently
constructed ACTUAL original geometric Q_EF finite projection from
R25; this is the remaining extension-block comparison, and
it must not be concealed by the new exactness.

Uncompiled source candidate; no build or axiom audit executed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The two ACTUAL finite-projective stage quotient coordinates
on the original two-stage ambient degree-zero model.
The original source model's coordinate is discarded, not
its nonacyclic degree-one extension block. -/
def originalFiniteStageQuotientCoordinates
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoStageAmbientFiniteModel C E F N hN).P0 →ₗ[𝓞 K]
    (TwoTermH0 (commonCechTruncation C
        (restrictQuot E.ι (twistDown F.ι N))) ×
      TwoTermH0 (commonCechTruncation C
        (restrictQuot F.ι N))) := by
  let A := originalTwoStageKernelFiniteModel C E F N hN
  let QE := TwoTermH0 (commonCechTruncation C
    (restrictQuot E.ι (twistDown F.ι N)))
  let QF := TwoTermH0 (commonCechTruncation C (restrictQuot F.ι N))
  exact
    (((LinearMap.snd (𝓞 K) A.P0 QE).comp
      (LinearMap.fst (𝓞 K) (A.P0 × QE) QF)).prod
        (LinearMap.snd (𝓞 K) (A.P0 × QE) QF))

/-- Actual finite ambient coordinates map to their two true
original finite-flat supported H0 components. -/
@[simp] theorem originalFiniteStageQuotientCoordinates_apply
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (a : (originalTwoStageKernelFiniteModel C E F N hN).P0)
    (e : TwoTermH0 (commonCechTruncation C
      (restrictQuot E.ι (twistDown F.ι N))))
    (f : TwoTermH0 (commonCechTruncation C
      (restrictQuot F.ι N))) :
    originalFiniteStageQuotientCoordinates C E F N hN ((a,e),f) =
      (e,f) := rfl

/-- The original geometric H0 splitting identifies the
TWO actual staged quotient coordinates with one total
supported quotient H0. This is a strict O_K-linear map
in finite degree zero, with no class-level comparison. -/
def originalFiniteStageTotalQuotientMap
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (originalTwoStageAmbientFiniteModel C E F N hN).d
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N))) where
  f0 := (originalSupportedS6H0SplitEF C E F N hN).toLinearMap.comp
    (originalFiniteStageQuotientCoordinates C E F N hN)
  f1 := 0
  comm := by
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _

/-- The source-kernel inclusion into the finite staged ambient
term is the literal a↦((a,0),0), with BOTH genuine finite
extension blocks remaining in the differential. -/
@[simp] theorem originalTwoStageFiniteCompositeInjection_f0_apply
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (a : (originalTwoStageKernelFiniteModel C E F N hN).P0) :
    (originalTwoStageFiniteCompositeInjection C E F N hN).f0 a =
      ((a,0),0) := rfl

/-- The ORIGINAL finite three-stage total quotient has a genuine
degree-zero short exact row: no assumption of surjectivity or
kernel exactness is given as a hypothesis. -/
def originalFiniteStageTotalRow0
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExactRow (𝓞 K)
      (originalTwoStageKernelFiniteModel C E F N hN).P0
      (originalTwoStageAmbientFiniteModel C E F N hN).P0
      (TwoTermH0 (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))) where
  i := (originalTwoStageFiniteCompositeInjection C E F N hN).f0
  q := (originalFiniteStageTotalQuotientMap C E F N hN).f0
  injective := by
    intro a b h
    have hh := congrArg (fun z =>
      (z.1.1 : (originalTwoStageKernelFiniteModel C E F N hN).P0)) h
    simpa using hh
  surjective := by
    intro z
    let σ := originalSupportedS6H0SplitEF C E F N hN
    let p := σ.symm z
    refine ⟨((0,p.1),p.2), ?_⟩
    change σ p = z
    exact σ.apply_symm_apply z
  exact := by
    rintro ⟨⟨a,e⟩,f⟩
    change
      originalSupportedS6H0SplitEF C E F N hN (e,f) = 0 ↔
        ∃ x, ((x,0),0) = ((a,e),f)
    constructor
    · intro h
      have hp : (e,f) = (0,0) := by
        apply (originalSupportedS6H0SplitEF C E F N hN).injective
        simpa using h
      have he : e = 0 := congrArg Prod.fst hp
      have hf : f = 0 := congrArg Prod.snd hp
      exact ⟨a, by simp [he,hf]⟩
    · rintro ⟨x,h⟩
      have hp : (e,f) = (0,0) := by
        have ht := congrArg (fun z =>
          (z.1.2,z.2)) h
        simpa using ht.symm
      rw [hp]
      exact map_zero _

/-- The original nonacyclic staged two-insertion finite model fits
into a real degreewise exact two-term sequence with the
ACTUAL original integral total supported H0 quotient.
The original differential is untouched, including all its
off-diagonal H1 extension information. -/
def originalFiniteStageTotalExact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExactTwoTerm
      (originalTwoStageKernelFiniteModel C E F N hN).d
      (originalTwoStageAmbientFiniteModel C E F N hN).d
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N))) where
  row0 := originalFiniteStageTotalRow0 C E F N hN
  row1 := ExtensionModel.finiteRow1
    (originalTwoStageKernelFiniteModel C E F N hN)
  square_i := by
    change LinearMap.id ∘ₗ
      (originalTwoStageKernelFiniteModel C E F N hN).d =
      (originalTwoStageAmbientFiniteModel C E F N hN).d ∘ₗ
        (originalTwoStageFiniteCompositeInjection C E F N hN).f0
    exact (originalTwoStageFiniteCompositeInjection C E F N hN).comm.symm
  square_q := by
    apply LinearMap.ext
    intro z
    exact Subsingleton.elim _ _

end ArithCoh.DRR.Divisor
