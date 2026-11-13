import FaltingsRRVerticalOwnCoordinateMap
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean
open scoped Classical TensorProduct BigOperators Matrix
local macro "verticalOwnMap%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateMap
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


private theorem verticalOwnIndex_measurePreserving (q : Fin 2) :
    MeasurePreserving ((verticalOwnMap% verticalOwnIndexEquiv) C hregular hdim x v hx N hN q) := by
  have h := volume_measurePreserving_piCongrLeft
    (fun _ : Fin (originalHRRank C M q) => mixedEmbedding.mixedSpace K)
    (finCongr ((verticalOwnMap% verticalOwnRank) C hregular hdim x v hx N hN q))

  exact h

#print axioms verticalOwnIndex_measurePreserving
end ArithCoh.Faltings.RiemannRochConstruction
