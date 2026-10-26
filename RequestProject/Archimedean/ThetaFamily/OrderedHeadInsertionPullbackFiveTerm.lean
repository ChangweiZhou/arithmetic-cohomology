import RequestProject.Archimedean.ThetaFamily.OrderedHeadFiveTermCarriers
import RequestProject.Archimedean.ThetaFamily.InsertionRowFiveTermNormalization

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# The actual ordered five-term normalization on the named original carriers

The result type is inferred from the exact normalized receiver application.
Its full printed-type audit is mandatory. Each genuine target cohomology
input and the receiver argument uses the identical named original object and
scalar definition. There is no reconstructed determinant statement or local
notation expansion at this boundary. All geometric row data are constructed
by the checked ordered-carrier owner; no comparison is a hypothesis.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.OrderedFamily

namespace ArithCoh.Archimedean.ThetaFamily

/-- The original five-term square and proved identity middle for the actual ordered row.
Only genuine target HR finiteness and supported quotient H1 zero are inputs;
Both kernel and coefficient H1 factors remain in the inferred square and identity. -/
def orderedHeadInsertionPullback_fiveTerm_naturality
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (r : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ (r + 1)).left)
    (hb : b ≫ (orderedParameters C σ (r + 1)).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)
    [hExt : HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
    [hK0 : FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPointKernel C σ r b hb E) 0)]
    [hK1 : FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPointKernel C σ r b hb E) 1)]
    [hN0 : FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPulledTail C σ r b hb E) 0)]
    [hN1 : FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPulledTail C σ r b hb E) 1)]
    [hQ0 : FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPointQuotient C σ r b hb E) 0)]
    [hQ1 : Subsingleton (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPointQuotient C σ r b hb E) 1)] :=
  insertionRowFiveTerm_square_and_middle
    (X := complexFibre C σ) (hExt := hExt) (φ := orderedHeadFibreScalar C σ)
    (L := (orderedHeadPulledInsertionRow C σ r b hb E).X₁)
    (M := orderedHeadPulledTail C σ r b hb E)
    (Q := (orderedHeadPulledInsertionRow C σ r b hb E).X₃)
    (L' := orderedHeadPointKernel C σ r b hb E)
    (Q' := orderedHeadPointQuotient C σ r b hb E)
    (f := (orderedHeadPulledInsertionRow C σ r b hb E).f)
    (g := (orderedHeadPulledInsertionRow C σ r b hb E).g)
    (w := (orderedHeadPulledInsertionRow C σ r b hb E).zero)
    (f' := (orderedHeadPointInsertionRow C σ r b hb E).f)
    (g' := (orderedHeadPointInsertionRow C σ r b hb E).g)
    (w' := (orderedHeadPointInsertionRow C σ r b hb E).zero)
    (e := orderedHeadStoredInsertionRowIso C σ r b hb E hSmooth hE)
    (hT := orderedHeadPointInsertionRow_shortExact C σ r b hb E hSmooth hE)
    (hmid := orderedHeadStoredInsertionRowIso_middle C σ r b hb E hSmooth hE)
    (hL0 := hK0) (hL1 := hK1) (hM0 := hN0) (hM1 := hN1)
    (hQ0 := hQ0) (hQ1 := hQ1)

end ArithCoh.Archimedean.ThetaFamily
