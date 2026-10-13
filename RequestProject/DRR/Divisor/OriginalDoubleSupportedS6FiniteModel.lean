module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedS6H1
public import RequestProject.SerreLambda.CommonCechFiniteModel

/-!
# An actual finite projective model of the ORIGINAL total supported S6 complex

The common double-Cartier quotient Q_{E,F}(N) is not itself a
locally-rank-one sheaf. Thus one CANNOT invoke the ordinary
`commonCechFiniteModel C Q_total hL` by manufacturing a false
`LocallyRankOne Q_total` hypothesis.

Instead, the earlier supported quotient cohomology results provide
exactly the independent hypotheses of the ALREADY PROVED
`exists_finiteProjectiveModel` constructor for a two-term complex:

  (1) H0 of the UNCHANGED commonCechTruncation C Q_total
      is finite projective over O_K, proved by the two genuine
      finite-flat supported H0 exact rows.
  (2) Projectivity implies flatness, hence torsion-freeness
      over the original Dedekind base O_K.
  (3) Its ACTUAL S6 H1 (whole cokernel including integral torsion)
      is zero, by the original degreewise exact S6 supported rows.

We build a genuine `FiniteProjectiveModel` of exactly the
original total quotient S6 differential, not of a selected
cohomology vector space or a made-up quotient model. Its
augmentation and quasi-isomorphism are produced by the EXISTING
constructor. This supplies an actual total-quotient model for
the next graded double-insertion filtration comparison.

This is source-only (uncompiled) and does not itself identify the
two original `arithmeticTwoStageInsertion` determinants. The
further 3-by-3 graded model comparison and Koszul sign remain open.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Projective total original supported S6 H0 is torsion-free
over O_K, by the existing projective-flat-Dedekind theorem.
No freeness or torsion-freeness of arbitrary affine Cech cochains
is assumed. -/
theorem originalDoubleSupportedS6H0_torsionFree
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.IsTorsionFree (𝓞 K)
      (TwoTermH0 (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))) := by
  haveI := originalDoubleSupportedS6H0_projective C E F N hN
  letI : Module.Flat (𝓞 K)
      (TwoTermH0 (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))) := inferInstance
  exact ArithCoh.isTorsionFree_of_flat_dedekind

/-- The original common double-supported S6 H1 module is finite,
indeed ZERO, by the exact full two-term supported filtration.
It is not obtained by ignoring the extension block. -/
theorem originalDoubleSupportedS6H1_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Finite (𝓞 K)
      (TwoTermH1 (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))) := by
  haveI := originalDoubleSupportedS6H1_subsingleton C E F N hN
  exact module_finite_of_subsingleton

/-- The ORIGINAL total supported S6 differential admits a genuine
finite-projective TWO-TERM model, without a nonexistent
line-bundle structure on the total supported quotient. -/
theorem exists_originalDoubleSupportedS6FiniteModel
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Nonempty (FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))) := by
  refine exists_finiteProjectiveModel ?_ ?_ ?_
  · exact originalDoubleSupportedS6H0_finite C E F N hN
  · exact originalDoubleSupportedS6H0_torsionFree C E F N hN
  · exact originalDoubleSupportedS6H1_finite C E F N hN

/-- The SAME original total quotient Cech model serves E/F and F/E
ordered insertion comparisons, since the middle sheaf/differential
is literally shared by the two original exact S6 sequences. -/
def originalDoubleSupportedS6FiniteModel
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N)) :=
  Classical.choice (exists_originalDoubleSupportedS6FiniteModel C E F N hN)

end ArithCoh.DRR.Divisor
