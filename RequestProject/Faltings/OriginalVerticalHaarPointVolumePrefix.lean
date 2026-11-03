import RequestProject.Faltings.OriginalVerticalHaarPointMapCut
import RequestProject.Faltings.OriginalVerticalHaarPointMatrixCoordinate

/-! Source-only continuation of the exact original vertical determinant action.
Both H0 and inverse-dual H1 are retained. The original complex sheaf-arrow
comparison and common admissible norm are NOT hypotheses or conclusions here. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped TensorProduct Classical
local macro "verticalFrameCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameGeneric%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalGenericOriginalIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameMatrix%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateDeterminant
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameMap%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalGenericMapReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameChange%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsImageRowBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.imageDensity_topDetVector_change)
local macro "unfoldVerticalHaarLowerBasis" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateDeterminant
    `ArithCoh.Faltings.RiemannRochConstruction.verticalOwnLowerBasis)
  `(tactic| delta $n)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)
local notation "M" => originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN
local notation "hM" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim x v hx N hN
local notation "g" q:arg => (verticalFrameGeneric% verticalOriginalGenericIso)
  C hregular hdim x v hx N hN q
local notation "bA" q:arg => (verticalFrameMatrix% verticalOwnLowerBasis)
  C hregular hdim x v hx N hN q
local notation "bB" q:arg => (verticalFrameCoordinates% originalHRBasis) C M hM q
local notation "D" q:arg => (verticalFrameMatrix% verticalOwnMatrix)
  C hregular hdim x v hx N hN q
local notation "eA" q:arg => originalHaarPointScalarExtension C N hN σ q
local notation "eB" q:arg => originalHaarPointScalarExtension C M hM σ q

/-- The degreewise exterior image in these actual, unmodified bases. -/
theorem originalVerticalHaarPointMatrix_top (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    topExteriorTransport (originalVerticalHaarPointMap C hregular hdim x v hx N hN σ q)
      (topDetVector (((bA q).baseChange ℂ).map (eA q))) =
      σ (D q).det • topDetVector (((bB q).baseChange ℂ).map (eB q)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [topExteriorTransport_topDetVector,
    (verticalFrameChange%) _ (((bB q).baseChange ℂ).map (eB q))]
  congr 1
  have hb : ⇑((((bA q).baseChange ℂ).map (eA q)).map
      (originalVerticalHaarPointMap C hregular hdim x v hx N hN σ q)) =
      (fun i => (eB q) ((1 : ℂ) ⊗ₜ[K] (g q) ((bA q) i))) := by
    funext i
    simp only [Basis.map_apply, Basis.baseChange_apply, originalVerticalHaarPointMap,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  rw [hb]
  exact originalVerticalHaarPointMatrix_coordinate C hregular hdim x v hx N hN σ q


local notation "pA" q:arg => (verticalFrameDensity% originalHRPointTopBasis) C N hN σ q
local notation "pB" q:arg => (verticalFrameDensity% originalHRPointTopBasis) C M hM σ q
local notation "F" q:arg => originalVerticalHaarPointMap C hregular hdim x v hx N hN σ q

/-- The lower Jacobian basis differs from the original chi basis only by its
proved length equality, which is already sign-free on top exterior powers. -/
theorem originalVerticalHaarPoint_sourceTop (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    topDetVector (((bA q).baseChange ℂ).map (eA q)) = detVector (pA q) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let b := (verticalFrameCoordinates% originalHRBasis) C N hN q
  let hr := (verticalFrameGeneric% verticalOriginalGenericRank) C hregular hdim x v hx N hN q
  have hb : ((bA q).baseChange ℂ).map (eA q) =
      ((b.baseChange ℂ).map (eA q)).reindex (finCongr hr) := by
    apply DFunLike.ext
    intro i
    simp only [Basis.map_apply, Basis.baseChange_apply, Basis.reindex_apply]
    apply congrArg (eA q)
    apply congrArg (fun z : K ⊗[𝓞 K] HR (baseHom C.f) N q => (1 : ℂ) ⊗ₜ[K] z)
    unfoldVerticalHaarLowerBasis
    exact Basis.reindex_apply _ _ _
  rw [hb, topDetVector_reindex_finCongr]
  rw [originalHaarPointTopBasis_eq, imageDensityBaseChangedBasis_topDetVector]

/-- The exact scalar on the original chi degree-q exterior generator. -/
theorem originalVerticalHaarPoint_top (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    topExteriorTransport (F q) (detVector (pA q)) =
      σ (D q).det • detVector (pB q) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← originalVerticalHaarPoint_sourceTop C hregular hdim x v hx N hN σ q,
    originalVerticalHaarPointMatrix_top]
  rw [originalHaarPointTopBasis_eq, imageDensityBaseChangedBasis_topDetVector]

/-- No row is chosen here: this is H0 followed by inverse-dual H1 of the
same original vertical cohomology arrow. -/
def originalVerticalHaarPointLambda :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointLambda C σ (complexLine C σ N) ≃ₗ[ℂ] pointLambda C σ (complexLine C σ M) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact cohomologyExteriorTransport (F 0) (F 1)

/-- The literal inverse-dual H1 coordinate supplies the denominator. -/
theorem originalVerticalHaarPoint_dual :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (topExteriorTransport (F 1)).symm.dualMap (detCoordinate (pA 1)).toLinearMap =
      (σ (D 1).det)⁻¹ • (detCoordinate (pB 1)).toLinearMap := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let T := topExteriorTransport (F 1)
  have hz : σ (D 1).det ≠ 0 := (map_ne_zero σ).2
    ((verticalFrameMatrix% verticalOwnMatrix_det_ne_zero) C hregular hdim x v hx N hN 1)
  have hs : T.symm (detVector (pB 1)) = (σ (D 1).det)⁻¹ • detVector (pA 1) := by
    apply T.injective
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul,
      originalVerticalHaarPoint_top, smul_smul, inv_mul_cancel₀ hz, one_smul]
  apply detExterior_linearMap_ext (pB 1)
  change detCoordinate (pA 1) (T.symm (detVector (pB 1))) =
    (σ (D 1).det)⁻¹ * detCoordinate (pB 1) (detVector (pB 1))
  rw [hs, LinearEquiv.map_smul, detCoordinate_detVector, detCoordinate_detVector]
  rfl

#print axioms originalVerticalHaarPointMatrix_top
#print axioms originalVerticalHaarPoint_sourceTop
#print axioms originalVerticalHaarPoint_top
#print axioms originalVerticalHaarPoint_dual
end ArithCoh.Faltings.RiemannRochConstruction
