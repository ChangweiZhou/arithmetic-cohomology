import FaltingsRRActualIntegralConeExterior
import FaltingsRRActualFinitePointCohomology
import FaltingsRRActualCompatiblePointContraction
import FaltingsRRActualIntegralPointCohomology

/-! PRIVATE UNCOMPILED SOURCE ASSEMBLY. Actual original arithmetic lambda
to original complex HR determinant. The auxiliary cochain inner products
below only select splittings for the EXISTING basis-independent cohomology
determinant map. They are never used as Faltings norms or Haar densities. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct nonZeroDivisors
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.FiniteHermitian ArithCoh.DRR.ComplexComparison
open ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction

private def originalFiniteCoordinateCore {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ V) : InnerProductSpace.Core ℂ V := by
  let e := b.equivFun.trans (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  exact {
    inner := fun x y => inner ℂ (e x) (e y)
    conj_inner_symm := fun x y => inner_conj_symm _ _
    re_inner_nonneg := fun x => inner_self_nonneg
    add_left := fun x y z => by rw [map_add,inner_add_left]
    smul_left := fun x y z => by rw [map_smul,inner_smul_left]
    definite := fun x hx => e.injective ((inner_self_eq_zero.mp hx).trans (map_zero e).symm) }

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (σ : K →+* ℂ)
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local notation "M" => commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
local notation "p₀" => integralDeterminantData (𝓞 K) K M.P0
local notation "p₁" => integralDeterminantData (𝓞 K) K M.P1
local notation "V₀" => complexTerm (R := 𝓞 K) (K := K) M.P0
local notation "V₁" => complexTerm (R := 𝓞 K) (K := K) M.P1
local notation "d" => complexDifferential (K := K) M.d
local instance : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
local instance : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
local instance : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
local notation "e₀" => originalRRFiniteModelPointH0 C.toProjectiveFlatRelativeCurve L hL M σ
local notation "e₁" => originalRRFiniteModelPointH1 C.toProjectiveFlatRelativeCurve L hL M σ
local notation "H₀" => pointH C.toProjectiveFlatRelativeCurve σ
  (complexLine C.toProjectiveFlatRelativeCurve σ L) 0
local notation "H₁" => pointH C.toProjectiveFlatRelativeCurve σ
  (complexLine C.toProjectiveFlatRelativeCurve σ L) 1
local instance : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
local instance : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁

private def originalArithmeticPointH0Basis :
    Module.Basis (Fin (Module.finrank ℂ H₀)) ℂ (H0 d) :=
  (Module.finBasis ℂ H₀).map e₀.symm

private def originalArithmeticPointH1Basis :
    Module.Basis (Fin (Module.finrank ℂ H₁)) ℂ (H1 d) :=
  (Module.finBasis ℂ H₁).map (e₁.symm.trans (cokernelHarmonicEquiv d))

private def originalArithmeticPointABasis :
    Module.Basis (Fin (Module.finrank ℂ (A d))) ℂ (A d) := Module.finBasis ℂ (A d)

private def originalArithmeticPointBBasis :
    Module.Basis (Fin (Module.finrank ℂ (A d))) ℂ (B d) :=
  (originalArithmeticPointABasis C L hL σ).map (dA d)

private theorem originalArithmeticPointRank0 :
    p₀.rank = Module.finrank ℂ H₀ + Module.finrank ℂ (A d) := by
  have he := Fintype.card_congr ((complexTermBasis p₀).indexEquiv
    (originalInsertionAdaptedBasis0 d (originalArithmeticPointH0Basis C L hL σ)
      (originalArithmeticPointABasis C L hL σ)))
  simpa only [Fintype.card_fin] using he

private theorem originalArithmeticPointRank1 :
    p₁.rank = Module.finrank ℂ H₁ + Module.finrank ℂ (A d) := by
  have he := Fintype.card_congr ((complexTermBasis p₁).indexEquiv
    (originalInsertionAdaptedBasis1 d (originalArithmeticPointH1Basis C L hL σ)
      (originalArithmeticPointBBasis C L hL σ)))
  simpa only [Fintype.card_fin] using he

/-- The actual finite exterior line contracts to the original geometric HR
line. The two rank rewrites are derived from actual bases, not RR premises. -/
def originalArithmeticExteriorToPointLambda :
    DetLine p₀.rank p₁.rank V₀ V₁ ≃ₗ[ℂ]
      pointLambda C.toProjectiveFlatRelativeCurve σ
        (complexLine C.toProjectiveFlatRelativeCurve σ L) := by
  have h0 := originalArithmeticPointRank0 C L hL σ
  have h1 := originalArithmeticPointRank1 C L hL σ
  rw [h0,h1]
  exact (cohomologyDeterminantEquiv d
    (originalArithmeticPointH0Basis C L hL σ) (originalArithmeticPointH1Basis C L hL σ)
    (originalArithmeticPointABasis C L hL σ) (originalArithmeticPointBBasis C L hL σ)).trans
      (detLineMap e₀ e₁)

/-- Fixed canonical map needed by the actual DRR insertion/Serre composite.
This is not defined by the desired norm identity or by a chosen scalar. -/
def originalArithmeticPointLambdaEquiv :
    (ℂ ⊗[𝓞 K] arithmeticLambdaLine C L hL) ≃ₗ[ℂ]
      pointLambda C.toProjectiveFlatRelativeCurve σ
        (complexLine C.toProjectiveFlatRelativeCurve σ L) :=
  (integralExteriorCoordinate p₀ p₁).trans
    (originalArithmeticExteriorToPointLambda C L hL σ)

/- SOURCE ONLY / UNCOMPILED APPEND FRAGMENT.
Add `import FaltingsRRActualCompatiblePointContraction` to the fixed owner;
append this INSIDE FaltingsRRActualArithmeticPointDeterminant's existing
namespace and variable section before its final end. Reuses its EXACT local
coordinate-core instances, private bases, and actual H0/full-H1 maps. -/

/-- The finite compatible-extension calculation uses exactly the already
fixed geometric lambda comparison. No new cochain core or metric is chosen. -/
theorem originalArithmeticExteriorToPointLambda_contraction :
    originalArithmeticExteriorToPointLambda C L hL σ =
      (OriginalCompatibleExtension.lineDegree (complexTermBasis p₀) (complexTermBasis p₁)).trans
        ((OriginalCompatibleExtension.cohomologyContraction d).trans
          (cohomologyExteriorTransport e₀ e₁)) := by
  let a := originalArithmeticPointH0Basis C L hL σ
  let c := (Module.finBasis ℂ H₁).map e₁.symm
  let b := originalArithmeticPointBBasis C L hL σ
  have hc : c.map (cokernelHarmonicEquiv d) =
      originalArithmeticPointH1Basis C L hL σ := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    rfl
  have hb : b.map (dA d).symm = originalArithmeticPointABasis C L hL σ := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    exact (dA d).symm_apply_apply _
  have hdeg : OriginalCompatibleExtension.lineDegree (a.map e₀) (c.map e₁) =
      LinearEquiv.refl ℂ (pointLambda C.toProjectiveFlatRelativeCurve σ
        (complexLine C.toProjectiveFlatRelativeCurve σ L)) := rfl
  rw [OriginalCompatibleExtension.cohomologyContraction,
    OriginalCompatibleExtension.contractionInFrames_independent d _ _ _ a c b]
  unfold OriginalCompatibleExtension.contractionInFrames
  rw [LinearEquiv.trans_assoc, LinearEquiv.trans_assoc,
    OriginalCompatibleExtension.lineDegree_detLineMap a c e₀ e₁, hdeg,
    LinearEquiv.trans_refl]
  unfold OriginalCompatibleExtension.contraction
  rw [hc,hb]
  unfold originalArithmeticExteriorToPointLambda
  exact OriginalCompatibleExtension.lineDegree_rewrite
    (originalArithmeticPointRank0 C L hL σ) (originalArithmeticPointRank1 C L hL σ)
    (complexTermBasis p₀) (complexTermBasis p₁)
    (OriginalCompatibleExtension.sourceBasis d a b (OriginalCompatibleExtension.sourceRow d).chooseSection)
    (OriginalCompatibleExtension.targetBasis d c b (OriginalCompatibleExtension.targetRow d).chooseSection)
    ((cohomologyDeterminantEquiv d
      (originalArithmeticPointH0Basis C L hL σ) (originalArithmeticPointH1Basis C L hL σ)
      (originalArithmeticPointABasis C L hL σ) (originalArithmeticPointBBasis C L hL σ)).trans
        (detLineMap e₀ e₁))

/-- The scalar-extended original arithmetic lambda map is unchanged. -/
theorem originalArithmeticPointLambdaEquiv_cohomology :
    originalArithmeticPointLambdaEquiv C L hL σ =
      (integralExteriorCoordinate p₀ p₁).trans
        ((OriginalCompatibleExtension.lineDegree (complexTermBasis p₀) (complexTermBasis p₁)).trans
          ((OriginalCompatibleExtension.cohomologyContraction d).trans
            (cohomologyExteriorTransport e₀ e₁))) := by
  rw [originalArithmeticPointLambdaEquiv, originalArithmeticExteriorToPointLambda_contraction]

/-- The fixed original point lambda map in the exact generic cone receiver's
notation. Its auxiliary core is the same one used in the definition above. -/
theorem originalArithmeticPointLambdaEquiv_cohomologyCoordinate :
    originalArithmeticPointLambdaEquiv C L hL σ =
      (originalIntegralCohomologyCoordinate p₀ p₁ M.d).trans
        (cohomologyExteriorTransport e₀ e₁) := by
  rw [originalArithmeticPointLambdaEquiv_cohomology]
  rfl

/- PRIVATE SOURCE APPEND. Same fixed-owner namespace and coordinate cores. -/

private theorem originalCohomologyTransport_conjugate
    {V0 V1 W0 W1 A0 A1 B0 B1 : Type*}
    [AddCommGroup V0] [Module ℂ V0] [AddCommGroup V1] [Module ℂ V1]
    [AddCommGroup W0] [Module ℂ W0] [AddCommGroup W1] [Module ℂ W1]
    [AddCommGroup A0] [Module ℂ A0] [AddCommGroup A1] [Module ℂ A1]
    [AddCommGroup B0] [Module ℂ B0] [AddCommGroup B1] [Module ℂ B1]
    {n m : ℕ} (b0 : Module.Basis (Fin n) ℂ V0) (b1 : Module.Basis (Fin m) ℂ V1)
    (p0 : V0 ≃ₗ[ℂ] A0) (p1 : V1 ≃ₗ[ℂ] A1)
    (q0 : W0 ≃ₗ[ℂ] B0) (q1 : W1 ≃ₗ[ℂ] B1)
    (f0 : V0 ≃ₗ[ℂ] W0) (f1 : V1 ≃ₗ[ℂ] W1) :
    (cohomologyExteriorTransport p0 p1).trans
      (cohomologyExteriorTransport ((p0.symm.trans f0).trans q0)
        ((p1.symm.trans f1).trans q1)) =
    (cohomologyExteriorTransport f0 f1).trans (cohomologyExteriorTransport q0 q1) := by
  apply LinearEquiv.ext
  intro x
  rw [← OriginalCompatibleExtension.topLineVector_spans b0 b1 x]
  simp only [LinearEquiv.trans_apply, map_smul]
  congr 1
  rw [OriginalCompatibleExtension.topLineVector_transport,
    OriginalCompatibleExtension.topLineVector_transport,
    OriginalCompatibleExtension.topLineVector_transport,
    OriginalCompatibleExtension.topLineVector_transport]
  congr 1 <;> apply Module.Basis.eq_of_apply_eq <;> intro i <;>
    simp only [Module.Basis.map_apply, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]

variable (L' : C.X.Modules) (hL' : LocallyRankOne L')
local notation "N" => commonCechFiniteModel C.toProjectiveFlatRelativeCurve L' hL'
local notation "q₀" => integralDeterminantData (𝓞 K) K N.P0
local notation "q₁" => integralDeterminantData (𝓞 K) K N.P1
local notation "W₀" => complexTerm (R := 𝓞 K) (K := K) N.P0
local notation "W₁" => complexTerm (R := 𝓞 K) (K := K) N.P1
local instance : InnerProductSpace.Core ℂ W₀ := originalFiniteCoordinateCore (complexTermBasis q₀)
local instance : InnerProductSpace.Core ℂ W₁ := originalFiniteCoordinateCore (complexTermBasis q₁)
local instance : NormedAddCommGroup W₀ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup W₁ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : InnerProductSpace ℂ W₀ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ W₁ := InnerProductSpace.ofCore _
local notation "e'₀" => originalRRFiniteModelPointH0 C.toProjectiveFlatRelativeCurve L' hL' N σ
local notation "e'₁" => originalRRFiniteModelPointH1 C.toProjectiveFlatRelativeCurve L' hL' N σ

/-- Readback of an ACTUAL finite-model map on the original geometric HR
carriers. Its arrows are explicitly the original augmentation and base-change
maps, not a freely chosen cohomology identification. -/
def originalArithmeticModelPointH0 (f : TwoTermHom M.d N.d) (hf : IsQuasiIso f) :
    pointH C.toProjectiveFlatRelativeCurve σ (complexLine C.toProjectiveFlatRelativeCurve σ L) 0 ≃ₗ[ℂ]
      pointH C.toProjectiveFlatRelativeCurve σ (complexLine C.toProjectiveFlatRelativeCurve σ L') 0 :=
  (e₀.symm.trans (LinearEquiv.ofBijective (originalComplexConeHom (K := K) f).H0map
    (originalComplexConeHom_isQuasiIso f hf).1)).trans e'₀

def originalArithmeticModelPointH1 (f : TwoTermHom M.d N.d) (hf : IsQuasiIso f) :
    pointH C.toProjectiveFlatRelativeCurve σ (complexLine C.toProjectiveFlatRelativeCurve σ L) 1 ≃ₗ[ℂ]
      pointH C.toProjectiveFlatRelativeCurve σ (complexLine C.toProjectiveFlatRelativeCurve σ L') 1 :=
  (e₁.symm.trans (LinearEquiv.ofBijective (originalComplexConeHom (K := K) f).H1map
    (originalComplexConeHom_isQuasiIso f hf).2)).trans e'₁

/-- The fixed original arithmetic-lambda map commutes with the actual
normalized model transport. Identifying these explicit HR readbacks with a
particular geometric row uses that row's existing augmentation square. -/
theorem originalArithmeticPointLambdaEquiv_modelTransport
    (f : TwoTermHom M.d N.d) (hf : IsQuasiIso f) :
    ((twoTermDetTransport p₀ p₁ q₀ q₁ f hf).baseChange (𝓞 K) ℂ _ _).trans
      (originalArithmeticPointLambdaEquiv C L' hL' σ) =
    (originalArithmeticPointLambdaEquiv C L hL σ).trans
      (cohomologyExteriorTransport (originalArithmeticModelPointH0 C L hL σ L' hL' f hf)
        (originalArithmeticModelPointH1 C L hL σ L' hL' f hf)) := by
  rw [originalArithmeticPointLambdaEquiv_cohomologyCoordinate,
    originalArithmeticPointLambdaEquiv_cohomologyCoordinate,
    ← LinearEquiv.trans_assoc, originalTwoTermTransport_topCohomology]
  rw [LinearEquiv.trans_assoc, LinearEquiv.trans_assoc]
  congr 1
  exact (originalCohomologyTransport_conjugate
    (Module.finBasis ℂ (TwoTermH0 (complexDifferential (K := K) M.d)))
    (Module.finBasis ℂ (TwoTermH1 (complexDifferential (K := K) M.d)))
    e₀ e₁ e'₀ e'₁ _ _).symm

end ArithCoh.Faltings.RiemannRochConstruction
