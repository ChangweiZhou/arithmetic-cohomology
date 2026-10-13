module

public import RequestProject.DRR.Divisor.InsertionKernel
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# Cokernel filtration of two original divisor insertions

For the literal kernel inclusions `N(-F)(-E) → N(-F) → N`, the first quotient embeds in
the total quotient, with quotient the second insertion quotient. The maps are the canonical
cokernel maps of these actual sheaf inclusions. No abstract exactness or comparison datum is
supplied. Identifying this filtration with finite Čech models is a separate step.
-/

@[expose] public section

noncomputable section

universe v u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ArithCoh.DRR.Divisor

section Categorical

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B D : C} (f : A ⟶ B) (g : B ⟶ D)

/-- The canonical cokernel sequence for a composable pair. -/
abbrev cokernelFiltration : ShortComplex C :=
  (kernelCokernelCompSequence.snakeInput f g).L₃

/-- A monomorphic second map gives the actual short exact cokernel filtration. -/
theorem cokernelFiltration_shortExact [Mono g] :
    (cokernelFiltration f g).ShortExact := by
  have h := kernelCokernelCompSequence_exact f g
  have hz : (h.sc 2).f = 0 := (isZero_kernel_of_mono g).eq_of_src _ _
  have hm : Mono (cokernelFiltration f g).f :=
    ((h.sc 2).exact_iff_mono hz).mp (h.exact 2)
  exact
    { exact := (kernelCokernelCompSequence.snakeInput f g).L₃_exact
      mono_f := hm
      epi_g := by dsimp [cokernelFiltration, kernelCokernelCompSequence.snakeInput]; infer_instance }

@[reassoc (attr := simp)]
theorem cokernelFiltration_first_π :
    cokernel.π f ≫ (cokernelFiltration f g).f = g ≫ cokernel.π (f ≫ g) := by
  simp [cokernelFiltration, kernelCokernelCompSequence.snakeInput]

@[reassoc (attr := simp)]
theorem cokernelFiltration_second_π :
    cokernel.π (f ≫ g) ≫ (cokernelFiltration f g).g = cokernel.π g := by
  simp [cokernelFiltration, kernelCokernelCompSequence.snakeInput]

end Categorical

section OriginalInsertions

variable {X E F : Scheme.{u}} (ι : E ⟶ X) (κ : F ⟶ X) (N : X.Modules)

/-- The original inclusion `N(-F)(-E) → N(-F)`. -/
abbrev firstInsertion : twistDown ι (twistDown κ N) ⟶ twistDown κ N :=
  (insertionSequence ι (twistDown κ N)).f

/-- The original inclusion `N(-F) → N`. -/
abbrev secondInsertion : twistDown κ N ⟶ N :=
  (insertionSequence κ N).f

/-- The quotient filtration of the two original insertion morphisms. -/
abbrev doubleInsertionCokernel : ShortComplex X.Modules :=
  cokernelFiltration (firstInsertion ι κ N) (secondInsertion κ N)

/-- The two original sheaf inclusions produce a short exact filtration of their cokernels. -/
theorem doubleInsertionCokernel_shortExact :
    (doubleInsertionCokernel ι κ N).ShortExact :=
  cokernelFiltration_shortExact _ _

/-- The inclusion of the first quotient is induced by the literal second insertion. -/
@[reassoc (attr := simp)]
theorem doubleInsertionCokernel_first_π :
    cokernel.π (firstInsertion ι κ N) ≫ (doubleInsertionCokernel ι κ N).f =
      (insertionSequence κ N).f ≫
        cokernel.π ((insertionSequence ι (twistDown κ N)).f ≫
          (insertionSequence κ N).f) :=
  cokernelFiltration_first_π _ _

/-- The second quotient map is induced by the identity on the original ambient sheaf. -/
@[reassoc (attr := simp)]
theorem doubleInsertionCokernel_second_π :
    cokernel.π ((insertionSequence ι (twistDown κ N)).f ≫
      (insertionSequence κ N).f) ≫ (doubleInsertionCokernel ι κ N).g =
        cokernel.π ((insertionSequence κ N).f) :=
  cokernelFiltration_second_π _ _

end OriginalInsertions

end ArithCoh.DRR.Divisor
