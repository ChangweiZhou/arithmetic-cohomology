module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! New reconstruction, 2026-10-09; requires fresh Lean validation.

Assemble the ordinary orthonormal bases of mutually orthogonal finite
subspaces whose supremum is dense into a Hilbert basis of the original
space. This is the missing adapter between the published compact spectrum
and a diagonal heat construction. -/

@[expose] public noncomputable section

open Set Submodule

namespace ArithCoh.Archimedean

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {ι : Type*} (V : ι → Submodule 𝕜 E)
  {α : ι → Type*} [∀ i, Fintype (α i)]
  (b : ∀ i, OrthonormalBasis (α i) 𝕜 (V i))

omit [CompleteSpace E] in
theorem orthogonalFamilyBasis_span :
    span 𝕜 (range (fun a : Sigma α => (b a.1 a.2 : E))) = ⨆ i, V i := by
  rw [range_sigma_eq_iUnion_range, span_iUnion]
  congr 1
  funext i
  apply (span_range_subtype_eq_top_iff (V i)
    (fun j => (b i j).property)).mp
  change span 𝕜 (range (b i)) = ⊤
  exact (b i).toBasis.span_eq

def orthogonalFamilyHilbertBasis
    (hV : OrthogonalFamily 𝕜 (fun i => V i) (fun i => (V i).subtypeₗᵢ))
    (hdense : (⨆ i, V i).topologicalClosure = ⊤) : HilbertBasis (Sigma α) 𝕜 E :=
  HilbertBasis.mk (hV.orthonormal_sigma_orthonormal (fun i => (b i).orthonormal))
    (by
      change ⊤ ≤ (span 𝕜 (range (fun a : Sigma α => (b a.1 a.2 : E)))).topologicalClosure
      rw [orthogonalFamilyBasis_span V b, hdense])

@[simp] theorem orthogonalFamilyHilbertBasis_apply
    (hV : OrthogonalFamily 𝕜 (fun i => V i) (fun i => (V i).subtypeₗᵢ))
    (hdense : (⨆ i, V i).topologicalClosure = ⊤) (a : Sigma α) :
    orthogonalFamilyHilbertBasis V b hV hdense a = (b a.1 a.2 : E) := by
  simp only [orthogonalFamilyHilbertBasis, HilbertBasis.coe_mk]
  rfl

theorem orthogonalFamilyHilbertBasis_mem
    (hV : OrthogonalFamily 𝕜 (fun i => V i) (fun i => (V i).subtypeₗᵢ))
    (hdense : (⨆ i, V i).topologicalClosure = ⊤) (a : Sigma α) :
    orthogonalFamilyHilbertBasis V b hV hdense a ∈ V a.1 := by
  rw [orthogonalFamilyHilbertBasis_apply]
  exact (b a.1 a.2).property

end ArithCoh.Archimedean
