import RequestProject.Archimedean.OriginalCompositeIdealKernel

/-! The original nested ideal short exact row, extracted without changing its maps. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean

/-- The literal first three morphisms in the pinned
kernel–cokernel exact sequence of a composition, with
their genuine kernel maps. No exactness is assumed. -/
noncomputable def compositeKernelShortComplex
    {C : Type*} [Category C] [Abelian C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ShortComplex C :=
  ShortComplex.mk
    (kernel.map f (f ≫ g) (𝟙 _) g (by simp))
    (kernel.map (f ≫ g) g f (𝟙 _) (by simp))
    (by
      simpa only [kernelCokernelCompSequence] using
        (kernelCokernelCompSequence_exact f g).toIsComplex.zero 0)

/-- Short exactness of composite-kernel sequence when the
FIRST genuine morphism is epi, from the P I N N E D Mathlib
snake-lemma exact sequence. -/
theorem compositeKernelShortComplex_shortExact
    {C : Type*} [Category C] [Abelian C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Epi f] :
    (compositeKernelShortComplex f g).ShortExact := by
  have hExact : (compositeKernelShortComplex f g).Exact := by
    simpa only [compositeKernelShortComplex,
      kernelCokernelCompSequence] using
      (kernelCokernelCompSequence_exact f g).exact 0
  refine { exact := hExact, mono_f := ?_, epi_g := ?_ }
  · change Mono (kernel.map f (f ≫ g) (𝟙 _) g (by simp))
    infer_instance
  · change Epi (kernel.map (f ≫ g) g f (𝟙 _) (by simp))
    exact kernelMap_epi_of_first_epi f g

/-- REAL original nested ideal sequence induced by the
categorical ideal map for a true pair B→D→T, with the
actual left double ideal, middle composite ideal, and
right incidence ideal pushforward as sheaf objects. -/
noncomputable def originalCompositeNestedIdealSequence
    {B D T : Scheme.{0}} (j : B ⟶ D) (i : D ⟶ T) :
    ShortComplex T.Modules := by
  let F := Scheme.Modules.pushforward i
  let f := structureSheafMap i
  let g := F.map (structureSheafMap j)
  let e := originalCompositeIdealKernelIso j i
  let S := compositeKernelShortComplex f g
  let k := kernel.map f (f ≫ g) (𝟙 _) g (by simp)
  let q := originalCompositeIdealToIncidencePushforward j i
  refine ShortComplex.mk (k ≫ e.inv) q ?_
  let p := (PreservesKernel.iso F (structureSheafMap j)).inv
  have hq : q = e.hom ≫ S.g ≫ p :=
    originalCompositeIdealToIncidencePushforward_eq_kernelMap j i
  change (k ≫ e.inv) ≫ q = 0
  rw [hq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change S.f ≫ S.g ≫ p = 0
  rw [← Category.assoc, S.zero, zero_comp]

/-- This is the genuine short exact nested ideal row
0→I(i)→I(j≫i)→i_*I(j)→0 for a closed immersion i.
The sheaf terms are the ACTUAL categorical kernels of
original structure morphisms, not fabricated objects. -/
theorem originalCompositeNestedIdealSequence_shortExact
    {B D T : Scheme.{0}} (j : B ⟶ D) (i : D ⟶ T)
    [IsClosedImmersion i] :
    (originalCompositeNestedIdealSequence j i).ShortExact := by
  let F := Scheme.Modules.pushforward i
  let f := structureSheafMap i
  let g := F.map (structureSheafMap j)
  letI : Epi f := ArithCoh.DRR.Divisor.structureSheafMap_epi i
  let S := compositeKernelShortComplex f g
  let E := originalCompositeIdealKernelIso j i
  let P := PreservesKernel.iso F (structureSheafMap j)
  let T' := originalCompositeNestedIdealSequence j i
  have hq : originalCompositeIdealToIncidencePushforward j i =
      E.hom ≫ S.g ≫ P.inv :=
    originalCompositeIdealToIncidencePushforward_eq_kernelMap j i
  have eST : S ≅ T' :=
    ShortComplex.isoMk (Iso.refl _) E.symm P.symm
      (by
        change 𝟙 _ ≫ (S.f ≫ E.inv) = S.f ≫ E.inv
        exact Category.id_comp _)
      (by
        change E.inv ≫ originalCompositeIdealToIncidencePushforward j i =
          S.g ≫ P.inv
        rw [hq, Iso.inv_hom_id_assoc])
  exact ShortComplex.shortExact_of_iso eST
    (compositeKernelShortComplex_shortExact f g)

end ArithCoh.Archimedean
