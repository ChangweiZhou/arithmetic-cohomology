import FaltingsRRVerticalCoherentCovolumes
import RequestProject.FiniteHermitian.DeterminantMap

/-! SOURCE ONLY. Exact next original-carrier vertical chi application.
This file fixes the original maps/bases and the density subtraction. It does
not postulate a Jacobian, a determinant isometry, or the chi increment.
The rank proof needed to square the matrix is explicitly an unresolved
APPLICATION of the actual vertical complex isomorphism and point naturality,
not a new geometry or generic Haar theorem. The exact carrier application is registered for a bounded check; no final increment is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open scoped Classical TensorProduct BigOperators Matrix
local macro "verticalChiCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiIndex%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFiniteIndex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiMixed%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalActualMixedIndices
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiCoherent%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalCoherentCovolumes
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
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
  (N : C.X.Modules) (hN : LocallyRankOne N)
local notation "M" => originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN
local notation "hM" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim x v hx N hN
local notation "S" => directVerticalOriginalRow C hregular hdim x v hx N hN

/-- Not a surrogate rational isomorphism: the scalar extension of the
ORIGINAL literal-row cohomology arrow. Its inverse is not selected here. -/
private def verticalOriginalGenericMap (q : ℕ) :
    (K ⊗[𝓞 K] HR (baseHom C.f) N q) →ₗ[K]
      (K ⊗[𝓞 K] HR (baseHom C.f) M q) :=
  ((verticalChiIndex% verticalF) C hregular hdim x v hx N hN q).baseChange K

/-- The same original generic bases used by both accepted Haar definitions.
No basis on an unrelated copy of the cohomology is introduced. -/
private def verticalOriginalRectangularMatrix (q : ℕ) :
    Matrix (Fin (originalHRRank C M q)) (Fin (originalHRRank C N q)) K :=
  LinearMap.toMatrix
    ((verticalChiCoordinates% originalHRBasis) C N hN q)
    ((verticalChiCoordinates% originalHRBasis) C M hM q)
    (verticalOriginalGenericMap C hregular hdim x v hx N hN q)

/-- The actual (possibly rectangular) mixed-coordinate arrow. Its definition
uses the same canonical mixed embedding as both original cohomology lattices. -/
private def verticalOriginalMixedMap (q : ℕ) :
    originalHRMixedSpace C N q →ₗ[ℝ] originalHRMixedSpace C M q :=
  (Matrix.toLin' ((verticalOriginalRectangularMatrix
    C hregular hdim x v hx N hN q).map (mixedEmbedding K))).restrictScalars ℝ

/-- Entrywise readback on the ORIGINAL integral cohomology, using the same
existing matrix proof as FirstMixedImage. No point naturality is needed here. -/
private theorem verticalOriginalMixedMap_integral (q : ℕ)
    (a : HR (baseHom C.f) N q) :
    verticalOriginalMixedMap C hregular hdim x v hx N hN q
      ((verticalChiCoordinates% originalHRMixedMap) C N hN q a) =
        (verticalChiCoordinates% originalHRMixedMap) C M hM q
          ((verticalChiIndex% verticalF) C hregular hdim x v hx N hN q a) := by
  let bN := (verticalChiCoordinates% originalHRBasis) C N hN q
  let bM := (verticalChiCoordinates% originalHRBasis) C M hM q
  let fK := verticalOriginalGenericMap C hregular hdim x v hx N hN q
  let A := verticalOriginalRectangularMatrix C hregular hdim x v hx N hN q
  funext i
  change (A.map (mixedEmbedding K) *ᵥ
    (fun k => mixedEmbedding K (bN.repr ((1 : K) ⊗ₜ[𝓞 K] a) k))) i = _
  calc
    _ = mixedEmbedding K ((A *ᵥ
        (fun k => bN.repr ((1 : K) ⊗ₜ[𝓞 K] a) k)) i) := by
      simpa only [Function.comp_def] using
        (RingHom.map_mulVec (mixedEmbedding K) A
          (fun k => bN.repr ((1 : K) ⊗ₜ[𝓞 K] a) k) i).symm
    _ = mixedEmbedding K (bM.repr (fK ((1 : K) ⊗ₜ[𝓞 K] a)) i) :=
      congrArg (fun z : Fin (originalHRRank C M q) → K => mixedEmbedding K (z i))
        (LinearMap.toMatrix_mulVec_repr bN bM fK ((1 : K) ⊗ₜ[𝓞 K] a))
    _ = mixedEmbedding K (bM.repr ((1 : K) ⊗ₜ[𝓞 K]
        (verticalChiIndex% verticalF) C hregular hdim x v hx N hN q a) i) := by
      congr 2
    _ = _ := rfl

/-- The coherent image is the image of the ORIGINAL lower lattice, not an
independently supplied full lattice. This statement includes torsion in HR;
its mixed realization kills that torsion by the already accepted map. -/
private theorem verticalOriginalMixedMap_lattice_image (q : ℕ) :
    Set.range (fun a : HR (baseHom C.f) N q =>
      (verticalChiCoordinates% originalHRMixedMap) C M hM q
        ((verticalChiIndex% verticalF) C hregular hdim x v hx N hN q a)) =
    verticalOriginalMixedMap C hregular hdim x v hx N hN q ''
      Set.range ((verticalChiCoordinates% originalHRMixedMap) C N hN q) := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩,
      verticalOriginalMixedMap_integral C hregular hdim x v hx N hN q a⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a,
      (verticalOriginalMixedMap_integral C hregular hdim x v hx N hN q a).symm⟩


#print axioms verticalOriginalMixedMap_integral
#print axioms verticalOriginalMixedMap_lattice_image
end ArithCoh.Faltings.RiemannRochConstruction
