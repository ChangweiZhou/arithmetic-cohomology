module

public import RequestProject.SerreLambda.P1SerreLambdaNormalization
public import RequestProject.SerreLambda.ArithmeticSerreTarget
public import RequestProject.Projective.P1Fiber
public import RequestProject.Projective.CanonicalGeometryComparison
public import RequestProject.PNSerreDuality.Canonical

/-!
# Concrete P¹ geometry and the residue finite-model coordinates

P¹ has its actual identity projective embedding and empty regular-equation
atlas. Its adjunction candidate is identified with the standard `O(-2)` using
the determinant of the empty conormal frame, with no chosen unit multiplier.
The finite residue maps are also identified with the established pairings on
actual sheaf cohomology and with the arithmetic trace/codifferent formula.

The remaining S6 comparison is the homotopy between the S3B geometric trace
and this residue map, after normalized target and finite-model comparisons.
That homotopy is not assumed or asserted here.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.P1Cech ArithCoh.P1Geom ArithCoh.SheafCoh
open ArithCoh.RelativeCanonical ArithCoh.Projective ArithCoh.Geom

namespace ArithCoh.SerreLambda

section SheafPairings

variable (R : Type*) [CommRing R] (n : ℤ)

/-- The finite trace in degree one is the already established pairing on
actual derived-functor sheaf cohomology, in its original coefficient charts. -/
theorem p1ResidueFiniteTrace1_sheaf
    (η : (twistAb R (-n - 2)).H' 1 ⊤) (s : (twistAb R n).H' 0 ⊤) :
    p1ResidueFiniteTrace1 R n (sheafH1_coeff R (-n - 2) η)
      (sheafH0_coeff R n s) = sheafSerrePairing R n s η := by
  rw [sheafH1_coeff_apply, sheafH0_coeff_apply, p1ResidueFiniteTrace1_apply]
  rfl

/-- The same actual-sheaf identification in the complementary degree. -/
theorem p1ResidueFiniteTrace0_sheaf
    (s : (twistAb R (-n - 2)).H' 0 ⊤) (η : (twistAb R n).H' 1 ⊤) :
    p1ResidueFiniteTrace0 R n (sheafH0_coeff R (-n - 2) s)
      (sheafH1_coeff R n η) = sheafSerrePairing' R n s η := by
  rw [sheafH0_coeff_apply, sheafH1_coeff_apply, p1ResidueFiniteTrace0_apply]
  rfl

end SheafPairings

section ArithmeticGeometry

variable (K : Type) [Field K] [NumberField K]

/-- The actual projective line as an LCI projective flat relative curve,
using the identity embedding, codimension zero, and its empty equations. -/
def p1SerreLCICurve : LCIProjectiveFlatRelativeCurve K where
  X := P1Proj (𝓞 K)
  f := p1Struct (𝓞 K)
  dimension := 1
  embedding := 𝟙 _
  closed := inferInstance
  overBase := by rw [Category.id_comp]; rfl
  flat := inferInstance
  relDimOne := p1Struct_fiber_dim
  codimension := 0
  codimension_add_one := rfl
  regularImmersion := identityRegularImmersionAtlas _

/-- The original `O(n)` sheaf has genuine local rank-one frames. -/
theorem p1SerreTwist_locallyRankOne (n : ℤ) :
    LocallyRankOne (P1Twist (𝓞 K) n) :=
  locallyRankOne_of_iso (PNTwist_p1_iso (𝓞 K) n).symm
    (pnTwist_locallyRankOne (𝓞 K) 1 n)

/-- The determinant of the actual empty conormal frame has transition one,
so its normal determinant line has the original unit trivialization. -/
def p1SerreNormalDeterminantIso :
    arithmeticNormalDeterminant (p1SerreLCICurve K) ≅
      SheafOfModules.unit (P1Proj (𝓞 K)).ringCatSheaf :=
  chartOneIso (conormalCover (p1SerreLCICurve K))
    (normalDeterminantCocycle (conormalCover (p1SerreLCICurve K))
      (conormalCoordinates (p1SerreLCICurve K)))
    (fun _ _ => by
      letI : IsEmpty (Fin (p1SerreLCICurve K).codimension) := by
        change IsEmpty (Fin 0)
        infer_instance
      exact Matrix.det_isEmpty)
    (p1SerreLCICurve K).regularImmersion.cover

/-- Pullback along the literal identity preserves the standard-coordinate
ambient canonical twist. -/
def p1SerreAmbientCanonicalIso :
    arithmeticAmbientCanonical (p1SerreLCICurve K) ≅ P1Twist (𝓞 K) (-2) :=
  (Scheme.Modules.pullbackId _).app (omegaPN (𝓞 K) 1) ≪≫ omegaPN_p1_iso (𝓞 K)

/-- The actual adjunction candidate on this identity embedding is `O(-2)`.
The isomorphism uses the empty determinant, identity pullback and tensor unit. -/
def p1SerreOmegaAdjIso :
    omegaAdj (p1SerreLCICurve K) ≅ P1Twist (𝓞 K) (-2) :=
  sheafTensorIso (p1SerreNormalDeterminantIso K) (p1SerreAmbientCanonicalIso K) ≪≫
    sheafTensorLeftUnitIso _

/-- The finite trace has the previously fixed number-field trace/codifferent
normalization on actual sheaf classes; the integral functional is unchanged. -/
theorem p1ResidueFiniteTrace1_codifferent (n : ℤ)
    (η : (twistAb (𝓞 K) (-n - 2)).H' 1 ⊤) (x : ArithCoh.NF.codiffSub K)
    (c : Pn0 (𝓞 K) n) :
    (ArithCoh.NF.traceResidueFunctional n η x c : ℚ) =
      Algebra.trace ℚ K ((x : K) *
        (p1ResidueFiniteTrace1 (𝓞 K) n (sheafH1_coeff (𝓞 K) (-n - 2) η) c : 𝓞 K)) := by
  have h := p1ResidueFiniteTrace1_sheaf (𝓞 K) n η ((sheafH0_coeff (𝓞 K) n).symm c)
  simp only [LinearEquiv.apply_symm_apply] at h
  rw [ArithCoh.NF.traceResidueFunctional_apply, h]

end ArithmeticGeometry

end ArithCoh.SerreLambda
