module

public import RequestProject.Archimedean.ComplexFibreOpenLineDescent
public import RequestProject.Archimedean.ComplexFibreUnitScalarReconstruction

/-!
# Actual scalar coordinates of a top-open smooth unit-line section

The literal top-open equivalence and the existing unit-core reconstruction
produce the global scalar. Its smoothness and the exact inverse identity supply
continuity and every original frame coefficient, with no new trivialization.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance abelUnitScalarPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The actual global smooth scalar reconstructed from the literal top-open section. -/
def abelUnitSectionScalar
    (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤) :
    ComplexRationalPoint C σ → ℂ :=
  (complexFibreUnitCoreToScalar C σ hSmooth
    (complexFibreOpenLineZeroTopEquiv C σ hSmooth O s)).val

theorem abelUnitSectionScalar_continuous
    (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤) :
    Continuous (abelUnitSectionScalar C σ hSmooth s) := by
  letI := complexFibreChartedSpace C σ hSmooth
  exact (complexFibreUnitCoreScalarValue_smooth C σ hSmooth
    (complexFibreOpenLineZeroTopEquiv C σ hSmooth O s)).continuous

/-- Every original frame coefficient is the genuine canonical unit coefficient
times the reconstructed scalar at the actual inverse-chart point. -/
theorem abelUnitSectionScalar_coefficient
    (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤)
    (a : ComplexFibreLineFrameChartIndex C σ O)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O ⊤ a).target}) :
    s.val a z = complexFibreCanonicalUnitCoefficient C σ hSmooth a z.val *
      abelUnitSectionScalar C σ hSmooth s ((φ a).symm z.val) := by
  let s₀ := complexFibreOpenLineZeroTopEquiv C σ hSmooth O s
  let f := complexFibreUnitCoreToScalar C σ hSmooth s₀
  have he := complexFibreUnitCoreToScalar_rightInverse C σ hSmooth s₀
  have hc := congrArg
    (fun v : complexFibreSmoothLineZeroSubmodule C σ hSmooth O =>
      v.val a ⟨z.val, z.property.1⟩) he
  exact hc.symm.trans
    (complexFibreScalarToUnitCore_apply C σ hSmooth f a z.val z.property.1)

end ArithCoh.Archimedean.ThetaFamily
