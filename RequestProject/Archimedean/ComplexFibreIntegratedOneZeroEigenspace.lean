module

public import RequestProject.Archimedean.ComplexFibreIntegratedFiniteWeakH1
public import RequestProject.Archimedean.ComplexFibreIntegratedPositiveDegreeComparison

/-!
# The actual degree-one zero eigenspace equals the harmonic complement

For the original densely defined closed Dolbeault operator T, the
domain-exact zero eigenspace of T T* is precisely ker T*, represented
in the original L² form Hilbert space as the orthogonal complement of
the actual closed dbar image.

Forward direction: if T T* y = 0 then formal adjointness gives
  ||T* y||² = <T* y, T* y> = <y, T T* y> = 0.
Thus T*y = 0 and y is perpendicular to range(T).

Reverse direction: the *already constructed* harmonic adjoint-graph
representative of every form in range(T)^orth has derivative zero;
the literal graph/domain conditions then prove T T* y = 0.

No bounded-operator surrogate, finite-dimensionality premise,
spectral-completeness assumption or GAGA result is supplied.
Finite dimensionality follows from the previously accepted
ComplexFibreIntegratedFiniteWeakH1, not from the positive basis.

DRAFT: requires fresh focused Lean compilation and dependency inspection.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance oneZeroModePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "T" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "Q" => LinearMap.range (ContinuousLinearMap.toLinearMap
  (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H))
local notation "Gstar" => complexFibreIntegratedAdjointGraph C σ hSmooth L P A H
local notation "Jstar" => complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H
local notation "Dstar" => complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H
local notation "Harm" => ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H
local notation "E1" => complexFibreIntegratedWeakOneLaplacianEigenspace C σ hSmooth L P A H

/-- The genuine degree-one zero eigenspace of T T* is the original range
orthogonal, with both unbounded operator domains retained. -/
theorem complexFibreIntegratedWeakOneLaplacianEigenspace_zero_eq_orthogonal :
    E1 (0 : ℂ) = Qᗮ := by
  ext y
  constructor
  · intro hy
    obtain ⟨hyDom, hTdom, hEig⟩ :=
      (complexFibreIntegratedWeakOneLaplacianEigenspace_mem
        C σ hSmooth L P A H 0 y).mp hy
    have hformal :=
      LinearPMap.adjoint_isFormalAdjoint
        (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth L P A H)
        ⟨y, hyDom⟩ ⟨(T).adjoint ⟨y, hyDom⟩, hTdom⟩
    have hstarZero : (T).adjoint ⟨y, hyDom⟩ = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      calc
        ⟪(T).adjoint ⟨y, hyDom⟩, (T).adjoint ⟨y, hyDom⟩⟫_ℂ =
            ⟪y, T ⟨(T).adjoint ⟨y, hyDom⟩, hTdom⟩⟫_ℂ := hformal
        _ = 0 := by rw [hEig]; simp
    apply (Submodule.mem_orthogonal Q y).mpr
    intro z hz
    rw [← complexFibreIntegratedDbarOperator_linear_range_eq
      C σ hSmooth L P A H] at hz
    obtain ⟨x, rfl⟩ := hz
    have h := LinearPMap.adjoint_isFormalAdjoint
      (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth L P A H)
      ⟨y, hyDom⟩ x
    rw [hstarZero, inner_zero_left] at h
    exact (inner_eq_zero_symm).mpr h.symm
  · intro hy
    let η : Qᗮ := ⟨y, hy⟩
    let g : Harm :=
      (complexFibreIntegratedHarmonicOneEquivOrthogonal
        C σ hSmooth L P A H).symm η
    have hval : Jstar g.val = y := by
      simpa only [g, η] using
        (complexFibreIntegratedHarmonicOneEquivOrthogonal_symm_input
          C σ hSmooth L P A H η)
    have hyDom : y ∈ (T).adjoint.domain := by
      rw [← hval]
      exact complexFibreIntegratedAdjointGraphInput_mem_domain
        C σ hSmooth L P A H g.val
    have hstarZero : (T).adjoint ⟨y, hyDom⟩ = 0 := by
      calc
        _ = (T).adjoint ⟨Jstar g.val,
          complexFibreIntegratedAdjointGraphInput_mem_domain
            C σ hSmooth L P A H g.val⟩ := by
              have he :
                  (⟨y, hyDom⟩ : (T).adjoint.domain) =
                    ⟨Jstar g.val,
                      complexFibreIntegratedAdjointGraphInput_mem_domain
                        C σ hSmooth L P A H g.val⟩ :=
                Subtype.ext hval.symm
              exact congrArg
                (fun v : (T).adjoint.domain => (T).adjoint v) he
        _ = Dstar g.val :=
          complexFibreIntegratedAdjointGraphDerivative_eq
            C σ hSmooth L P A H g.val
        _ = 0 := g.property
    have hTdom : (T).adjoint ⟨y, hyDom⟩ ∈ (T).domain := by
      rw [hstarZero]
      exact Submodule.zero_mem _
    apply (complexFibreIntegratedWeakOneLaplacianEigenspace_mem
      C σ hSmooth L P A H 0 y).mpr
    refine ⟨hyDom, hTdom, ?_⟩
    have heq :
        (⟨(T).adjoint ⟨y, hyDom⟩, hTdom⟩ : (T).domain) = 0 :=
      Subtype.ext hstarZero
    rw [heq, LinearPMap.map_zero]
    simp

/-- The actual degree-one zero eigenspace is finite dimensional, as a
direct consequence of the *already proved* finite weak H¹ theorem. -/
theorem complexFibreIntegratedWeakOneLaplacianEigenspace_zero_finiteDimensional :
    FiniteDimensional ℂ (E1 (0 : ℂ)) := by
  rw [complexFibreIntegratedWeakOneLaplacianEigenspace_zero_eq_orthogonal
    C σ hSmooth L P A H]
  exact complexFibreIntegratedDbarRange_orthogonal_finiteDimensional
    C σ hSmooth L P A H

end ArithCoh.Archimedean
