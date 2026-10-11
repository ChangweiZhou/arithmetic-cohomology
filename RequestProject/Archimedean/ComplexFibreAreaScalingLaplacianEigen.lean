module

public import RequestProject.Archimedean.ComplexFibreAreaScalingAdjointBijection
public import RequestProject.Archimedean.ComplexFibreIntegratedPositiveDegreeComparison

/-!
# M2: the original unbounded Dolbeault Laplacian eigenvalue scaling law

This is a domain-exact geometric step: the original closed dbar and
its Hilbert adjoint are related to those for the true rescaled smooth
area density cA by the independently derived completed unitary U_c.

For each eigenvector of the original *unbounded* T_A* T_A
with eigenvalue λ, this file maps it to an actual eigenvector of
T_(cA)* T_(cA) with eigenvalue λ/c, retaining BOTH unbounded domain
witnesses. No independently supplied `hscale` premise or equal
eigenvalue-array definitions enter the theorem.

The reverse eigenspace map and canonical reindexing of two RESOLVENT
Hilbert bases must still be checked before substituting this into
the constructed zeta-scaling interface, which expects two indexed
spectral controls. No Quillen/GAGA input is used here.

An isolated GitHub Actions compiler gate checks this exact proof and its axiom closure.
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

local instance areaScaleEigenPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc
local notation "E0" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "E1" => ComplexFibreLineL2 C σ hSmooth L P A1 H
local notation "T0" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "T1" => complexFibreIntegratedDbarOperator C σ hSmooth L P A1 H
local notation "U" => complexFibreLineL2AreaScaleUnitary C σ hSmooth L P A H c hc
local notation "alpha" => (Real.sqrt c : ℂ)⁻¹
local notation "L0" => complexFibreIntegratedWeakLaplacianEigenspace C σ hSmooth L P A H
local notation "L1" => complexFibreIntegratedWeakLaplacianEigenspace C σ hSmooth L P A1 H

/-- The two true adjoint scaling factors multiply to c⁻¹.
Here c is the actual constant area scaling, not a free spectral input. -/
theorem complexFibreAreaScaleAlpha_mul_self (c0 : ℝ) (hc0 : 0 < c0) :
    (Real.sqrt c0 : ℂ)⁻¹ * (Real.sqrt c0 : ℂ)⁻¹ = (c0 : ℂ)⁻¹ := by
  have hsq : (Real.sqrt c0 : ℂ) ^ 2 = (c0 : ℂ) := by
    norm_cast
    exact Real.sq_sqrt hc0.le
  calc
    (Real.sqrt c0 : ℂ)⁻¹ * (Real.sqrt c0 : ℂ)⁻¹ =
        ((Real.sqrt c0 : ℂ) * (Real.sqrt c0 : ℂ))⁻¹ := by
      rw [mul_inv_rev]
    _ = (c0 : ℂ)⁻¹ := by rw [← pow_two, hsq]

/-- Original domain-exact eigenvectors of T_A* T_A become genuine
eigenvectors of the ORIGINAL rescaled operator T_(cA)* T_(cA),
with the precise λ/c eigenvalue, not an abstract diagonal model. -/
theorem complexFibreIntegratedWeakLaplacianEigen_areaScale_forward
    (lam : ℂ) (x : E0) (hx : x ∈ L0 lam) :
    U x ∈ L1 (((c : ℂ)⁻¹) * lam) := by
  obtain ⟨hx0, hy0, he0⟩ :=
    (complexFibreIntegratedWeakLaplacianEigenspace_mem
      C σ hSmooth L P A H lam x).mp hx
  let y : ComplexFibreFormL2 C σ hSmooth L P H := T0 ⟨x, hx0⟩
  have hx1 : U x ∈ (T1).domain :=
    (complexFibreIntegratedDbarOperator_domain_areaScale_iff
      C σ hSmooth L P A H c hc x).mp hx0
  have hTval : T1 ⟨U x, hx1⟩ = alpha • y :=
    complexFibreIntegratedDbarOperator_areaScale_apply
      C σ hSmooth L P A H c hc x hx0
  have hy1 : y ∈ (T1).adjoint.domain :=
    (complexFibreIntegratedDbarAdjoint_areaScale_domain_iff
      C σ hSmooth L P A H c hc y).mp hy0
  have hTy : T1 ⟨U x, hx1⟩ ∈ (T1).adjoint.domain := by
    rw [hTval]
    exact ((T1).adjoint.domain).smul_mem alpha hy1
  have hz :
      (⟨T1 ⟨U x, hx1⟩, hTy⟩ : (T1).adjoint.domain) =
        alpha • (⟨y, hy1⟩ : (T1).adjoint.domain) :=
    Subtype.ext hTval
  have hA :=
    complexFibreIntegratedDbarAdjoint_areaScale_apply
      C σ hSmooth L P A H c hc y hy0
  have heq :
      (T1).adjoint ⟨T1 ⟨U x, hx1⟩, hTy⟩ =
        (((c : ℂ)⁻¹) * lam) • U x := by
    calc
      (T1).adjoint ⟨T1 ⟨U x, hx1⟩, hTy⟩ =
          (T1).adjoint (alpha • (⟨y, hy1⟩ : (T1).adjoint.domain)) :=
        congrArg (fun z : (T1).adjoint.domain => (T1).adjoint z) hz
      _ = alpha • (T1).adjoint ⟨y, hy1⟩ :=
        LinearPMap.map_smul _ _ _
      _ = alpha • (alpha • U ((T0).adjoint ⟨y, hy0⟩)) := by
        rw [hA]
      _ = alpha • (alpha • U (lam • x)) := by
        rw [he0]
      _ = (((c : ℂ)⁻¹) * lam) • U x := by
        calc
          _ = (alpha * (alpha * lam)) • U x := by
            rw [(U).map_smul, smul_smul, smul_smul, mul_assoc]
          _ = (((c : ℂ)⁻¹) * lam) • U x := by
            calc
              (alpha * (alpha * lam)) • U x =
                  ((alpha * alpha) * lam) • U x := by rw [mul_assoc]
              _ = (((c : ℂ)⁻¹) * lam) • U x := by
                rw [complexFibreAreaScaleAlpha_mul_self c hc]
  exact (complexFibreIntegratedWeakLaplacianEigenspace_mem
    C σ hSmooth L P A1 H (((c : ℂ)⁻¹) * lam) (U x)).mpr
      ⟨hx1, hTy, heq⟩

end ArithCoh.Archimedean
