module

public import RequestProject.DRR.Divisor.OriginalFiniteSplitTotalRow
public import RequestProject.DRR.Divisor.CurveInsertionSequence
public import RequestProject.DRR.InsertionMaps.FiltrationTwoTerm

/-!
# ORIGINAL compatible finite-projective E/F insertion tower: actual graded 3×3 diagram

The original R24 first and second E/F finite `ExtensionModel.middleModel`
stages have now been supplemented by the explicit ORIGINAL
geometric-H0 total quotient exact sequence (previous module):

   M_A -> M_B -> H0(Q_E(N(-F))) -> 0,
   M_B -> M_D -> H0(Q_F(N)) -> 0,
   M_A -> M_D -> H0(Q_EF(N)) -> 0.

The original finite-stage term modules M_A.P0/P1,
M_B.P0/P1, M_D.P0/P1 are FINITE PROJECTIVE by the
actual geometric insertion projectivity results. Each of
the THREE supported quotient H0 modules is finite projective
from the original finite-flat support / total quotient geometry.
There is NO unsupported projectivity of raw Čech cochains.

Here the FOUR real exact sequences of two-term complexes are
constructed, including the original supported H0 row
   [H0(Q_E) -> 0] -> [H0(Q_EF) -> 0] -> [H0(Q_F) -> 0].

We prove BOTH actual `FiltrationSquare`s in degrees 0 and 1
from their genuine finite stage coordinates. The ambient
differential in M_D is NOT replaced by a split differential:
its two actual successive off-diagonal extension blocks remain
unchanged. Thus the generic already proved
`canonicalInsertionMap_filtration` is applicable to this
ACTUAL finite-projective 3×3 diagram, with its complete
degree-one determinant inverse and Koszul sign.

CAUTION: The total-row finite quotient here comes from a
chosen integral split of the original geometric H0
filtration. Equality/homotopy with the separately constructed
R25 original geometric Q_EF finite quotient projection is NOT
yet established. Further, the corresponding F/E tower and its
quotient-factor graded permutation must be compared before the
two published arithmeticTwoStageInsertion maps can be equated.
Do not infer the latter from this single-order filtration.

Lean source candidate, NO compilation, CI or axiom execution.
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

/-- The original E-insertion's ACTUAL finite-model
degreewise short exact two-term row. -/
def originalFiniteStageFirstExact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExactTwoTerm
      (originalTwoStageKernelFiniteModel C E F N hN).d
      (originalTwoStageIntermediateFiniteModel C E F N hN).d
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (restrictQuot E.ι (twistDown F.ι N)))) := by
  let hNF := locallyRankOne_twistDown F.ι N F.cartier hN
  haveI := curveInsertionQuotientH0_projective C E
    (twistDown F.ι N) hNF
  exact ExtensionModel.finiteSequence
    (curveInsertionExact C E (twistDown F.ι N) hNF)
    (originalTwoStageKernelFiniteModel C E F N hN)

/-- The original F-insertion's ACTUAL finite-model
degreewise short exact two-term row. -/
def originalFiniteStageSecondExact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExactTwoTerm
      (originalTwoStageIntermediateFiniteModel C E F N hN).d
      (originalTwoStageAmbientFiniteModel C E F N hN).d
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C (restrictQuot F.ι N))) := by
  haveI := curveInsertionQuotientH0_projective C F N hN
  exact ExtensionModel.finiteSequence
    (curveInsertionExact C F N hN)
    (originalTwoStageIntermediateFiniteModel C E F N hN)

/-- The genuine original finite-flat supported H0 row,
with the same middle `H0_S6(Q_EF)`, encoded as an
actual concentrated exact two-term sequence. -/
def originalFiniteStageSupportedRow0
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExactRow (𝓞 K)
      (TwoTermH0 (commonCechTruncation C
        (restrictQuot E.ι (twistDown F.ι N))))
      (TwoTermH0 (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N)))
      (TwoTermH0 (commonCechTruncation C
        (restrictQuot F.ι N))) := by
  let σ := originalSupportedS6H0SplitEF C E F N hN
  let QE := TwoTermH0 (commonCechTruncation C
    (restrictQuot E.ι (twistDown F.ι N)))
  let QF := TwoTermH0 (commonCechTruncation C (restrictQuot F.ι N))
  refine {
    i := σ.toLinearMap.comp (LinearMap.inl (𝓞 K) QE QF)
    q := (LinearMap.snd (𝓞 K) QE QF).comp σ.symm.toLinearMap
    injective := ?_
    surjective := ?_
    exact := ?_ }
  · intro a b h
    apply (LinearMap.inl (𝓞 K) QE QF).injective
    exact σ.injective h
  · intro z
    exact ⟨σ (0,z), by simp [LinearMap.comp_apply]⟩
  · intro z
    constructor
    · intro h
      let p := σ.symm z
      have hzero : p.2 = 0 := h
      refine ⟨p.1, ?_⟩
      change σ (p.1,0) = z
      rw [← hzero]
      exact σ.apply_symm_apply z
    · rintro ⟨e, he⟩
      have h : σ.symm z = (e,0) := by
        rw [← he]
        simp
      change (σ.symm z).2 = 0
      rw [h]

/-- Exact-row data on the genuine empty degree-one
quotient: no phantom finite cohomology is introduced. -/
def originalFiniteEmptyRow1 :
    ExactRow (𝓞 K) PUnit PUnit PUnit where
  i := LinearMap.id
  q := 0
  injective := Function.injective_id
  surjective := by
    intro x
    exact ⟨0, Subsingleton.elim _ _⟩
  exact := by
    intro x
    constructor
    · intro _
      exact ⟨x,rfl⟩
    · intro _
      exact Subsingleton.elim _ _

/-- An ACTUAL exact two-term supported quotient row, formed
from the original geometric H0 exact filtration and
zero higher cohomology of the finite-flat supports. -/
def originalFiniteStageSupportedExact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExactTwoTerm
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (restrictQuot E.ι (twistDown F.ι N))))
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N)))
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (restrictQuot F.ι N))) where
  row0 := originalFiniteStageSupportedRow0 C E F N hN
  row1 := originalFiniteEmptyRow1
  square_i := by ext x; exact Subsingleton.elim _ _
  square_q := by ext x; exact Subsingleton.elim _ _

/-- The complete ORIGINAL finite 3×3 filtration commutes
in degree zero; the original image and quotient maps are
the LITERAL staged finite projective injections and
the chosen genuine geometric supported H0 splitting.
No determinant conclusion is inserted as a hypothesis. -/
theorem originalFiniteStageFiltrationSquare0
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    FiltrationSquare
      (originalFiniteStageFirstExact C E F N hN).row0
      (originalFiniteStageSecondExact C E F N hN).row0
      (originalFiniteStageSupportedExact C E F N hN).row0
      (originalFiniteStageTotalExact C E F N hN).row0 := by
  let σ := originalSupportedS6H0SplitEF C E F N hN
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · apply LinearMap.ext
    rintro ⟨a,e⟩
    rfl
  · apply LinearMap.ext
    rintro ⟨⟨a,e⟩,f⟩
    change (σ.symm (σ (e,f))).2 = f
    rw [σ.symm_apply_apply]

/-- The SAME genuine finite filtration commutes in degree
ONE, where all three original supported quotient terms are
zero but the ENTIRE original nonacyclic finite kernel
degree-one module is retained as the identity. -/
theorem originalFiniteStageFiltrationSquare1
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    FiltrationSquare
      (originalFiniteStageFirstExact C E F N hN).row1
      (originalFiniteStageSecondExact C E F N hN).row1
      (originalFiniteStageSupportedExact C E F N hN).row1
      (originalFiniteStageTotalExact C E F N hN).row1 := by
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _
  · apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _

/-- This product-split finite 3×3 model uses one original
nonacyclic stage differential and genuine finite projective
modules in both degrees. The original first/second finite
inclusions are precisely those used in the published
geometric insertion construction. -/
theorem originalFiniteStageFiltrationFirst_injection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalFiniteStageFirstExact C E F N hN).row0.i =
      (originalTwoStageFiniteFirstInjection C E F N hN).f0 := rfl

/-- Likewise for the actual second original Cartier inclusion,
with its unchanged full degree-one extension block. -/
theorem originalFiniteStageFiltrationSecond_injection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalFiniteStageSecondExact C E F N hN).row0.i =
      (originalTwoStageFiniteSecondInjection C E F N hN).f0 := rfl

end ArithCoh.DRR.Divisor
