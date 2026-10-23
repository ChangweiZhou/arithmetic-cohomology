module

public import Mathlib.Algebra.Homology.ExactSequence

/-! Exact recursive extension by an actual epimorphism onto the leftmost kernel.
This is a packaging lemma for the constructive recursion, not a resolution hypothesis
in a final existence theorem. -/
@[expose] public section
noncomputable section
universe v u
open CategoryTheory Limits

namespace ArithCoh.TwistGeneration
variable {C : Type u} [Category.{v} C] [Abelian C] {n : ℕ}
    (S : ComposableArrows C (n + 2)) {E : C} (p : E ⟶ S.left)

/-- Replace the leftmost object A→B by kernel(p)→E→B for a map p:E→A. -/
def replaceLeftByKernel : ComposableArrows C (n + 3) :=
  (S.δ₀.precomp (p ≫ S.map' 0 1)).precomp (kernel.ι p)

@[simp] theorem replaceLeftByKernel_left : (replaceLeftByKernel S p).left = kernel p := rfl
@[simp] theorem replaceLeftByKernel_obj_one : (replaceLeftByKernel S p).obj' 1 = E := rfl
@[simp] theorem replaceLeftByKernel_right : (replaceLeftByKernel S p).right = S.right := rfl

@[simp] theorem replaceLeftByKernel_obj_succ_succ (i : Fin (n + 2)) :
    (replaceLeftByKernel S p).obj i.succ.succ = S.obj i.succ := rfl

@[simp] theorem replaceLeftByKernel_map_zero_one :
    (replaceLeftByKernel S p).map' 0 1 = kernel.ι p := rfl

instance replaceLeftByKernel_mono : Mono ((replaceLeftByKernel S p).map' 0 1) :=
  inferInstanceAs (Mono (kernel.ι p))

/-- Extending an exact partial complex by an actual epi onto its monic leftmost
object gives another actual exact partial complex. -/
theorem replaceLeftByKernel_exact (hS : S.Exact) [Mono (S.map' 0 1)] [Epi p] :
    (replaceLeftByKernel S p).Exact := by
  have hz : (p ≫ S.map' 0 1) ≫ S.map' 1 2 = 0 := by
    rw [Category.assoc, hS.toIsComplex.zero 0, comp_zero]
  let T := ShortComplex.mk (p ≫ S.map' 0 1) (S.map' 1 2) hz
  let φ : T ⟶ S.sc hS.toIsComplex 0 := {
    τ₁ := p
    τ₂ := 𝟙 _
    τ₃ := 𝟙 _
    comm₁₂ := by simp [T]
    comm₂₃ := by simp [T] }
  haveI : Epi φ.τ₁ := inferInstanceAs (Epi p)
  haveI : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 (S.obj' 1)))
  haveI : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 (S.obj' 2)))
  have hT : T.Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr (hS.exact 0)
  have htail : (S.δ₀.precomp (p ≫ S.map' 0 1)).Exact :=
    ComposableArrows.exact_of_δ₀ hT.exact_toComposableArrows hS.δ₀
  have hz' : kernel.ι p ≫ (p ≫ S.map' 0 1) = 0 := by simp
  let K := ShortComplex.mk (kernel.ι p) (p ≫ S.map' 0 1) hz'
  let ψ : ShortComplex.kernelSequence p ⟶ K := {
    τ₁ := 𝟙 _
    τ₂ := 𝟙 _
    τ₃ := S.map' 0 1
    comm₁₂ := by simp [K]
    comm₂₃ := by simp [K] }
  haveI : Epi ψ.τ₁ := inferInstanceAs (Epi (𝟙 (kernel p)))
  haveI : IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 E))
  haveI : Mono ψ.τ₃ := by dsimp [ψ]; infer_instance
  have hK : K.Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).mp (ShortComplex.kernelSequence_exact p)
  exact ComposableArrows.exact_of_δ₀ hK.exact_toComposableArrows htail

end ArithCoh.TwistGeneration
