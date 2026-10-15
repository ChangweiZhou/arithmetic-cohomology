module

public import RequestProject.Archimedean.ComplexFibreOpenLineDbar

/-!
# Literal original line and dbar coefficient evaluations

Declaration-preserving extraction of the first four mathematical declarations
from ComplexFibreOriginalPatchEnergy. Their statement and proof bytes are
unchanged. The topology instance has a core-specific name, preserving the
original facade instance without a duplicate declaration. The import stops at
the already checked actual open-line differential; no finite-L2, partition-energy
or Rellich assertion is added to this coefficient layer.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance originalLineCoefficientCorePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

def complexFibreOriginalLineCoefficient
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target then
    f.val i ⟨z, hz, mem_univ _⟩ else 0

def complexFibreOriginalLineDbarCoefficient
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target then
    (complexFibreOpenLineDbar C σ hSmooth L ⊤ f).val i ⟨z, hz, mem_univ _⟩ 1 else 0

theorem complexFibreOriginalLineCoefficient_eq_representative
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    complexFibreOriginalLineCoefficient C σ hSmooth L f i z =
      complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i z := by
  classical
  rw [complexFibreOriginalLineCoefficient, dif_pos hz]
  exact ((complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L ⊤ f i).2
    ⟨z, hz, mem_univ _⟩).symm

theorem complexFibreOriginalLineDbarCoefficient_eq_representative
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    complexFibreOriginalLineDbarCoefficient C σ hSmooth L f i z =
      localDbar (complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i) z := by
  classical
  rw [complexFibreOriginalLineDbarCoefficient, dif_pos hz,
    complexFibreOpenLineDbar_apply C σ hSmooth L ⊤ f i z ⟨hz, mem_univ _⟩]
  simp [localDbarForm, form01, dbarz, Complex.conjCLE_apply]

end ArithCoh.Archimedean
