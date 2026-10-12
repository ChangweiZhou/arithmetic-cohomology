module

public import RequestProject.DRR.FractionFieldSteinitzTransport
public import RequestProject.DRR.MumfordS4Normalization

set_option maxHeartbeats 1600000

/-!
# Arithmetic Hodge class with canonical fraction-field transport

The previous structure-sheaf S4 Mumford normalization used an
unexplained `hFraction` equality of Picard classes. Its *class-level*
content is now derived instead from the two original projective
S4 terms' determinant ideals under the canonical equivalence

  FractionRing (𝓞 K) ≃ₐ[𝓞 K] K.

The remaining hypotheses are concrete **principal-factor equations**
for the images of those two determinant ideals, not Picard-class
normalizations and not the final Mumford relation.

Mathematically they follow from the semilinear tensor comparison
between the two fraction-field models and ordinary basis-change
determinants; formalizing this generator-level identity is the next
task. The original stable-family Cech-to-S4 quasi-isomorphism is also
still a separate geometric obligation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor
open ArithCoh.DRR.HorizontalIteration
open ArithCoh.DRR.MumfordS4Normalization
open ArithCoh.Moduli
open ArithCoh.Moduli.MumfordGlue
open ArithCoh.Mumford.IntegralLinesOmegaSq
open ArithCoh.Mumford.MumfordTwoTorsion

namespace ArithCoh.DRR.MumfordS4FractionBridge

/-- The genuinely canonical R-algebra identification of the two
fraction-field realizations used in the arithmetic DRR. -/
noncomputable def canonicalFractionEquiv
    {K : Type} [Field K] [NumberField K] :
    FractionRing (𝓞 K) ≃ₐ[𝓞 K] K :=
  FractionRing.algEquiv (𝓞 K) K

/-- Exactly two generator-level obligations for the ORIGINAL chosen
S4 projective terms P⁰/P¹ of the structure sheaf. This condition
does not refer to Hodge, Mumford, Deligne, DRR or Picard classes.
It is the direct target for semilinear basis transport.

The existential generators account for the arbitrary independently
chosen bases in the two generic fibres. -/
def unitS4PrincipalTransport
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) : Prop :=
  let M := unitS4Model C
  letI := M.acg0; letI := M.mod0; letI := M.fin0
  letI := M.acg1; letI := M.mod1; letI := M.fin1
  let e := canonicalFractionEquiv (K := K)
  (∃ x : K, x ≠ 0 ∧
    detIdeal (canBasis (𝓞 K) K M.P0) (canLattice (𝓞 K) K M.P0) =
      Submodule.span (𝓞 K) {x} *
        Submodule.map e.toLinearMap
          (detIdeal (canBasis (𝓞 K) (FractionRing (𝓞 K)) M.P0)
            (canLattice (𝓞 K) (FractionRing (𝓞 K)) M.P0))) ∧
  (∃ x : K, x ≠ 0 ∧
    detIdeal (canBasis (𝓞 K) K M.P1) (canLattice (𝓞 K) K M.P1) =
      Submodule.span (𝓞 K) {x} *
        Submodule.map e.toLinearMap
          (detIdeal (canBasis (𝓞 K) (FractionRing (𝓞 K)) M.P1)
            (canLattice (𝓞 K) (FractionRing (𝓞 K)) M.P1)))

/-- The original moduli Hodge class agrees with the actual geometric
structure-sheaf determinant when the Cech map and the two principal
determinant-ideal comparisons are supplied.

This theorem has NO free `hFraction` Picard equality. -/
theorem unit_hodge_eq_curveLambda_of_principal_transport
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (P : ModuliProblem.{0}) (inp : DetCohomologyInput P)
    (F : StableFamily P.stable (𝓞 K))
    (hqiso : (inp.cech F).qisoData
      (MumfordS4ModuliModel.ofFiniteProjectiveModel (unitS4Model C)))
    (hIdeal : unitS4PrincipalTransport C) :
    (hodgeSystem P inp).bundle F =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda
        C.toProjectiveFlatRelativeCurve := by
  let M := unitS4Model C
  letI := M.acg0; letI := M.mod0; letI := M.fin0
  letI := M.acg1; letI := M.mod1; letI := M.fin1
  change
    (∃ x : K, x ≠ 0 ∧
      detIdeal (canBasis (𝓞 K) K M.P0) (canLattice (𝓞 K) K M.P0) =
        Submodule.span (𝓞 K) {x} *
          Submodule.map (canonicalFractionEquiv (K := K)).toLinearMap
            (detIdeal (canBasis (𝓞 K) (FractionRing (𝓞 K)) M.P0)
              (canLattice (𝓞 K) (FractionRing (𝓞 K)) M.P0))) ∧
    (∃ x : K, x ≠ 0 ∧
      detIdeal (canBasis (𝓞 K) K M.P1) (canLattice (𝓞 K) K M.P1) =
        Submodule.span (𝓞 K) {x} *
          Submodule.map (canonicalFractionEquiv (K := K)).toLinearMap
            (detIdeal (canBasis (𝓞 K) (FractionRing (𝓞 K)) M.P1)
              (canLattice (𝓞 K) (FractionRing (𝓞 K)) M.P1))) at hIdeal
  rcases hIdeal with ⟨h0, h1⟩
  have hFraction :
      detComplexClass
        (MumfordS4ModuliModel.ofFiniteProjectiveModel (unitS4Model C)) =
        modelLambdaClass K (unitS4Model C) :=
    FractionFieldSteinitz.s4_detComplex_eq_modelLambda_of_principal_transports
      (unitS4Model C) (canonicalFractionEquiv (K := K)) h0 h1
  exact unit_hodge_eq_curveLambda_of_S4 C P inp F hqiso hFraction

/-- Class-level absolute Mumford normalization from the concrete
structure-sheaf S4 finite model and explicit determinant generators.
Global Mumford gluing and the Deligne/discriminant dictionary remain
separate visible hypotheses. -/
theorem unit_absolute_mumford_of_principal_transport
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (P : ModuliProblem.{0}) (inp : DetCohomologyInput P)
    (deligne discriminant : LineBundleSystem P)
    (F : StableFamily P.stable (𝓞 K))
    (I0 Pdl Dd : DetLattice K)
    (dict : MumfordDictionary P
      (mumfordDataOfDetCohomology P inp deligne discriminant) K I0 Pdl Dd)
    (h2 : MumfordTwoPrimary I0 Pdl Dd)
    (hodd : OddMumfordDatum I0 Pdl Dd)
    (kappa delta : CommRing.Pic (𝓞 K))
    (hqiso : (inp.cech F).qisoData
      (MumfordS4ModuliModel.ofFiniteProjectiveModel (unitS4Model C)))
    (hIdeal : unitS4PrincipalTransport C)
    (hDeligne : deligne.bundle F = kappa)
    (hDiscriminant : discriminant.bundle F = delta) :
    (unitLine C.toProjectiveFlatRelativeCurve).lambda
      C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta := by
  have hHodge :
      (mumfordDataOfDetCohomology P inp deligne discriminant).hodge.bundle F =
        (unitLine C.toProjectiveFlatRelativeCurve).lambda
          C.toProjectiveFlatRelativeCurve :=
    unit_hodge_eq_curveLambda_of_principal_transport C P inp F hqiso hIdeal
  exact MumfordAbsoluteBridge.curve_normalization_of_global_mumford
    C P (mumfordDataOfDetCohomology P inp deligne discriminant)
    F I0 Pdl Dd dict h2 hodd kappa delta
    hHodge hDeligne hDiscriminant

end ArithCoh.DRR.MumfordS4FractionBridge
