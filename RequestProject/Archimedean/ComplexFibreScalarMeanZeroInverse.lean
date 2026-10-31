module

public import RequestProject.Archimedean.ComplexFibreScalarAreaMeanZero
public import RequestProject.Archimedean.ComplexFibreScalarReducedInverse

/-!
# The actual normalized mean-zero scalar inverse

Under explicit preconnectedness of the original complex points, the genuine
kernel complement is identified with the literal integral-zero scalar L2
subspace. The constructed bounded reduced inverse therefore gives a bounded
mean-zero solution operator. Its output belongs to the actual unbounded
positive domain, solves the unshifted equation, and has exactly zero integral
for the arbitrary original area measure. No canonical measure or Green
integral-kernel assertion is introduced.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set InnerProductSpace
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance complexFibreScalarMeanZeroInversePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance complexFibreScalarMeanZeroInversePointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance complexFibreScalarMeanZeroInversePointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "E" => Lp ℂ 2 μ
local notation "M" => complexFibreScalarAreaMeanZero C σ hSmooth P A
local notation "N" => complexFibreScalarPositiveKernelComplement C σ hSmooth P A
local notation "L" => complexFibreScalarPositiveDbar C σ hSmooth P A
local notation "G" => complexFibreScalarReducedInverse C σ hSmooth P A

/-- Identity on scalar vectors, with the equality of carriers genuinely proved. -/
def complexFibreScalarMeanZeroComplementEquiv
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ)) : M ≃ₗᵢ[ℂ] N :=
  LinearIsometryEquiv.ofEq _ _
    (complexFibreScalarPositiveKernel_orthogonal_eq_meanZero C σ hSmooth P A hConnected).symm

/-- The actual bounded solution operator on the literal zero-integral space. -/
def complexFibreScalarMeanZeroInverse
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ)) : M →L[ℂ] M :=
  (complexFibreScalarMeanZeroComplementEquiv C σ hSmooth P A hConnected).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((G).comp
      (complexFibreScalarMeanZeroComplementEquiv C σ hSmooth P A hConnected).toContinuousLinearEquiv.toContinuousLinearMap)

/-- The normalized solution is in the actual positive operator graph. -/
theorem complexFibreScalarMeanZeroInverse_mem_positiveGraph
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ)) (f : M) :
    ((complexFibreScalarMeanZeroInverse C σ hSmooth P A hConnected f : E), (f : E)) ∈
      (L).graph :=
  complexFibreScalarReducedInverse_mem_positiveGraph C σ hSmooth P A
    (complexFibreScalarMeanZeroComplementEquiv C σ hSmooth P A hConnected f)

theorem complexFibreScalarMeanZeroInverse_mem_positiveDomain
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ)) (f : M) :
    (complexFibreScalarMeanZeroInverse C σ hSmooth P A hConnected f : E) ∈ (L).domain :=
  LinearPMap.mem_domain_of_mem_graph
    (complexFibreScalarMeanZeroInverse_mem_positiveGraph C σ hSmooth P A hConnected f)

/-- Genuine unbounded action on the constructed domain element. -/
theorem complexFibreScalarMeanZeroInverse_positive_apply
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ)) (f : M) :
    L ⟨(complexFibreScalarMeanZeroInverse C σ hSmooth P A hConnected f : E),
      complexFibreScalarMeanZeroInverse_mem_positiveDomain C σ hSmooth P A hConnected f⟩ =
      (f : E) :=
  (L).mem_graph_snd_inj ((L).mem_graph _)
    (complexFibreScalarMeanZeroInverse_mem_positiveGraph C σ hSmooth P A hConnected f) rfl

/-- The exact normalization uses the actual arbitrary original area measure. -/
theorem complexFibreScalarMeanZeroInverse_integral_zero
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ)) (f : M) :
    (∫ p, (complexFibreScalarMeanZeroInverse C σ hSmooth P A hConnected f : E) p ∂μ) = 0 :=
  (complexFibreScalarAreaMeanZero_mem C σ hSmooth P A _).mp
    (complexFibreScalarMeanZeroInverse C σ hSmooth P A hConnected f).property

/-- Uniqueness of the normalized genuine graph solution. -/
theorem complexFibreScalarMeanZeroInverse_unique
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ)) (f u : M)
    (hu : ((u : E), (f : E)) ∈ (L).graph) :
    u = complexFibreScalarMeanZeroInverse C σ hSmooth P A hConnected f := by
  have h := complexFibreScalarReducedInverse_unique C σ hSmooth P A
    (complexFibreScalarMeanZeroComplementEquiv C σ hSmooth P A hConnected f)
    (complexFibreScalarMeanZeroComplementEquiv C σ hSmooth P A hConnected u) hu
  calc
    u = (complexFibreScalarMeanZeroComplementEquiv C σ hSmooth P A hConnected).symm
        (complexFibreScalarMeanZeroComplementEquiv C σ hSmooth P A hConnected u) :=
      ((complexFibreScalarMeanZeroComplementEquiv C σ hSmooth P A hConnected).symm_apply_apply u).symm
    _ = (complexFibreScalarMeanZeroComplementEquiv C σ hSmooth P A hConnected).symm
        (G (complexFibreScalarMeanZeroComplementEquiv C σ hSmooth P A hConnected f)) :=
      congrArg (complexFibreScalarMeanZeroComplementEquiv C σ hSmooth P A hConnected).symm h
    _ = complexFibreScalarMeanZeroInverse C σ hSmooth P A hConnected f := rfl

/-- Every actual integral-zero forcing has exactly one actual graph solution
with zero integral; both assertions concern the original full scalar L2 carrier. -/
theorem complexFibreScalarMeanZeroInverse_existsUnique
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    (f : E) (hf : (∫ p, f p ∂μ) = 0) :
    ∃! u : E, (u, f) ∈ (L).graph ∧ (∫ p, u p ∂μ) = 0 := by
  let f0 : M := ⟨f, (complexFibreScalarAreaMeanZero_mem C σ hSmooth P A f).mpr hf⟩
  let u0 := complexFibreScalarMeanZeroInverse C σ hSmooth P A hConnected f0
  refine ⟨(u0 : E), ⟨complexFibreScalarMeanZeroInverse_mem_positiveGraph C σ hSmooth P A
    hConnected f0, complexFibreScalarMeanZeroInverse_integral_zero C σ hSmooth P A hConnected f0⟩, ?_⟩
  intro u hu
  let v : M := ⟨u, (complexFibreScalarAreaMeanZero_mem C σ hSmooth P A u).mpr hu.2⟩
  exact congrArg Subtype.val
    (complexFibreScalarMeanZeroInverse_unique C σ hSmooth P A hConnected f0 v hu.1)

end ArithCoh.Archimedean
