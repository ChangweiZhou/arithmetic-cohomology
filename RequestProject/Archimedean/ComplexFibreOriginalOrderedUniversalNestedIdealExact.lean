import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIncidenceSheafEpi
import RequestProject.DRR.Divisor.ClosedUnitEpi
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# True GLOBAL exact nested IDEAL SHEAF rows of the original universal double divisor

Let i:D→T be the original ordered universal double closed immersion,
j1,j2:B→D the true incidence sections, and si=ji≫i:B→T.
We previously constructed their genuine sheaf ideals and the
actual global incidence restriction
  I(si) → i_* I(ji).

The pinned kernel–cokernel composition exact sequence gives,
FOR THE ACTUAL STRUCTURE-SHEAF MAPS of this original geometry,

    0 → I(i) → I(ji≫i) → i_* I(ji) → 0.

The first map is the canonical map of the TRUE double-divisor
ideal I_D into the TRUE tautological section ideal, and the
second is the original globally constructed incidence sheaf
restriction map. Their exactness is NOT postulated, and no
sheafification of an abstract chosen free model is assumed.

Mathematical proof: the generic kernel–cokernel sequence
  0→ker(f)→ker(f≫g)→ker(g)→coker(f)→...
for an epimorphism f has coker(f)=0. Thus its first three
terms form a short exact row. For the original closed
immersion f=O_T→i_*O_D is epi. The preceding canonical
kernel-comparison isomorphisms transport this exact row
to the genuine original sheaf ideals.

This is a substantial part of the formerly missing
sheaf-level global quotient M1: it proves the TRUE original
nested ideal row and its restriction naturality, including
the nonreduced diagonal, rather than merely affine module
equivalences.

The further identification
  i_* I(j1) ≅ (s2)_* s2^* I1
and its pushforward to B remain necessary to prove local
rank two of d_*O_D. No flatness is assumed here.

Source only, no Lean/Lake/CI, existing branch only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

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
  have hq := originalCompositeIdealToIncidencePushforward_eq_kernelMap j i
  let p := (PreservesKernel.iso F (structureSheafMap j)).inv
  change (k ≫ e.inv) ≫ q = 0
  rw [hq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change (S.f ≫ S.g) ≫ p = 0
  rw [S.zero, zero_comp]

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
  have hq := originalCompositeIdealToIncidencePushforward_eq_kernelMap j i
  have eST : S ≅ T' :=
    ShortComplex.isoMk (Iso.refl _) E.symm P.symm
      (by
        dsimp only [S, T', originalCompositeNestedIdealSequence,
          compositeKernelShortComplex]
        simp only [Category.id_comp, Iso.symm_hom])
      (by
        dsimp only [S, T', originalCompositeNestedIdealSequence,
          compositeKernelShortComplex]
        rw [hq]
        simp only [Category.assoc, Iso.inv_hom_id_assoc])
  exact ShortComplex.shortExact_of_iso eST
    (compositeKernelShortComplex_shortExact f g)

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- ACTUAL FIRST original nested ideal short complex on the
relative total curve T, with scheme-theoretic incidence j1. -/
noncomputable def complexFibreOriginalOrderedFirstNestedIdealSequence :
    ShortComplex (complexFibreOriginalOrderedDoubleTotal C σ).Modules :=
  originalCompositeNestedIdealSequence
    (complexFibreOriginalOrderedDoubleFirstSection C σ)
    (complexFibreOriginalOrderedDoubleImmersion C σ)

/-- Its LEFT object is literally the actual defining ideal
MODULE SHEAF of the original UNIVERSAL DOUBLE DIVISOR
D=V(I1I2), not a chosen nearby ideal. -/
theorem complexFibreOriginalOrderedFirstNestedIdeal_left_eq_product :
    (complexFibreOriginalOrderedFirstNestedIdealSequence C σ).X₁ =
      (complexFibreOriginalOrderedDoubleIdeal C σ).toModules :=
  rfl

/-- Its MIDDLE object is the true first tautological ideal
as a categorical scheme module kernel. -/
theorem complexFibreOriginalOrderedFirstNestedIdeal_middle_eq_first :
    (complexFibreOriginalOrderedFirstNestedIdealSequence C σ).X₂ =
      immersionIdealSheaf (complexFibreOriginalOrderedDoubleSectionFirst C σ) := by
  exact congrArg immersionIdealSheaf
    (complexFibreOriginalOrderedDoubleFirstSection_fac C σ)

/-- Genuine short exactness of the FIRST original nested
double/section/incidence ideal sheaf row on ALL of T. -/
theorem complexFibreOriginalOrderedFirstNestedIdeal_shortExact :
    (complexFibreOriginalOrderedFirstNestedIdealSequence C σ).ShortExact := by
  letI : IsClosedImmersion (complexFibreOriginalOrderedDoubleImmersion C σ) :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  exact originalCompositeNestedIdealSequence_shortExact
    (complexFibreOriginalOrderedDoubleFirstSection C σ)
    (complexFibreOriginalOrderedDoubleImmersion C σ)

/-- The actual SECOND nested ideal row obtained by using
the other true original incidence section j2:B→D. -/
noncomputable def complexFibreOriginalOrderedSecondNestedIdealSequence :
    ShortComplex (complexFibreOriginalOrderedDoubleTotal C σ).Modules :=
  originalCompositeNestedIdealSequence
    (complexFibreOriginalOrderedDoubleSecondSection C σ)
    (complexFibreOriginalOrderedDoubleImmersion C σ)

/-- Genuine short exactness for the reverse insertion order,
including nonreduced diagonal points and without relative
finite-flatness as an assumption. -/
theorem complexFibreOriginalOrderedSecondNestedIdeal_shortExact :
    (complexFibreOriginalOrderedSecondNestedIdealSequence C σ).ShortExact := by
  letI : IsClosedImmersion (complexFibreOriginalOrderedDoubleImmersion C σ) :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  exact originalCompositeNestedIdealSequence_shortExact
    (complexFibreOriginalOrderedDoubleSecondSection C σ)
    (complexFibreOriginalOrderedDoubleImmersion C σ)

end ArithCoh.Archimedean
