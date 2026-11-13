import RequestProject.Archimedean.OriginalCompositeIdealRestriction
import RequestProject.DRR.Divisor.ClosedUnitEpi
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-! Exact original composite-ideal kernel comparison and epimorphism. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean

/-- Standard exactness consequence of the genuine
kernel–cokernel sequence of a composite: if f is epi,
the canonical induced map ker(f≫g)→ker(g) is epi.
No use of free/projective module hypotheses. -/
theorem kernelMap_epi_of_first_epi
    {C : Type*} [Category C] [Abelian C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Epi f] :
    Epi (kernel.map (f ≫ g) g f (𝟙 _) (by simp)) := by
  let k := kernel.map (f ≫ g) g f (𝟙 _) (by simp)
  have hδ : kernelCokernelCompSequence.δ f g = 0 := by
    rw [kernelCokernelCompSequence.δ_fac,
      cokernel.π_of_epi, comp_zero, neg_zero]
  have hex :
      (ShortComplex.mk k (kernelCokernelCompSequence.δ f g)
        (by simp only [hδ, comp_zero])).Exact := by
    simpa only [kernelCokernelCompSequence, k] using
      (kernelCokernelCompSequence_exact f g).exact 1
  exact (ShortComplex.exact_iff_epi (S :=
    (ShortComplex.mk k (kernelCokernelCompSequence.δ f g)
      (by simp only [hδ, comp_zero]))) hδ).mp hex


/-- True canonical comparison of the original composite
ideal sheaf and the literal kernel of its structure
restriction followed by the incidence structure map. -/
noncomputable def originalCompositeIdealKernelIso
    {B D T : Scheme.{0}} (j : B ⟶ D) (i : D ⟶ T) :
    let F := Scheme.Modules.pushforward i
    let f := structureSheafMap i
    let g := F.map (structureSheafMap j)
    immersionIdealSheaf (j ≫ i) ≅ kernel (f ≫ g) := by
  dsimp only
  let F := Scheme.Modules.pushforward i
  let f := structureSheafMap i
  let g := F.map (structureSheafMap j)
  let e := (Scheme.Modules.pushforwardComp j i).app
    (SheafOfModules.unit B.ringCatSheaf)
  have h : structureSheafMap (j ≫ i) = (f ≫ g) ≫ e.hom := by
    simpa only [Category.assoc] using (originalStructureSheafMap_comp j i)
  exact kernel.congr (structureSheafMap (j ≫ i)) ((f ≫ g) ≫ e.hom) h ≪≫
    kernelCompMono (f ≫ g) e.hom

/-- The above canonical kernel equivalence has the
EXPECTED inclusion into O_T; no hidden basis appears. -/
theorem originalCompositeIdealKernelIso_inclusion
    {B D T : Scheme.{0}} (j : B ⟶ D) (i : D ⟶ T) :
    let F := Scheme.Modules.pushforward i
    let f := structureSheafMap i
    let g := F.map (structureSheafMap j)
    (originalCompositeIdealKernelIso j i).hom ≫ kernel.ι (f ≫ g) =
      immersionIdealInclusion (j ≫ i) := by
  dsimp only
  unfold originalCompositeIdealKernelIso
  dsimp only [id]
  simp only [Iso.trans_hom, kernelCompMono_hom, kernel.congr_hom,
    immersionIdealInclusion, Category.assoc, kernel.lift_ι]

/-- The actual original incidence sheaf morphism is THE
composite-kernel arrow of the pinned kernel–cokernel
exact sequence, transported by the source-composition
and preserved-kernel isomorphisms. -/
theorem originalCompositeIdealToIncidencePushforward_eq_kernelMap
    {B D T : Scheme.{0}} (j : B ⟶ D) (i : D ⟶ T) :
    let F := Scheme.Modules.pushforward i
    let f := structureSheafMap i
    let g := F.map (structureSheafMap j)
    originalCompositeIdealToIncidencePushforward j i =
      (originalCompositeIdealKernelIso j i).hom ≫
        kernel.map (f ≫ g) g f (𝟙 _) (by simp) ≫
        (PreservesKernel.iso F (structureSheafMap j)).inv := by
  dsimp only
  let F := Scheme.Modules.pushforward i
  let f := structureSheafMap i
  let g := F.map (structureSheafMap j)
  let k := kernel.map (f ≫ g) g f (𝟙 _) (by simp)
  let e := originalCompositeIdealKernelIso j i
  let p := (PreservesKernel.iso F (structureSheafMap j)).inv
  have hι :
      (e.hom ≫ k ≫ p) ≫ F.map (immersionIdealInclusion j) =
      immersionIdealInclusion (j ≫ i) ≫ structureSheafMap i := by
    calc
      (e.hom ≫ k ≫ p) ≫ F.map (immersionIdealInclusion j) =
        (e.hom ≫ k) ≫ kernel.ι g := by
          simp only [Category.assoc, p, g, immersionIdealInclusion,
            PreservesKernel.iso_inv_ι]
      _ = e.hom ≫ kernel.ι (f ≫ g) ≫ f := by
        simp only [Category.assoc, k, kernel.map, kernel.lift_ι]
      _ = immersionIdealInclusion (j ≫ i) ≫ structureSheafMap i := by
        rw [← Category.assoc,
          originalCompositeIdealKernelIso_inclusion j i]
  apply (cancel_mono (F.map (immersionIdealInclusion j))).mp
  calc
    originalCompositeIdealToIncidencePushforward j i ≫
        F.map (immersionIdealInclusion j) =
      immersionIdealInclusion (j ≫ i) ≫ structureSheafMap i :=
        originalCompositeIdealToIncidencePushforward_comp_inclusion j i
    _ = (e.hom ≫ k ≫ p) ≫ F.map (immersionIdealInclusion j) := hι.symm

/-- The real sheaf-ideal restriction induced by ANY closed
immersion i:D→T is epi for the actual composite B→D→T.
This follows from pinned composition exactness, and does not
suppose that the relative doubled-point family is flat. -/
theorem originalCompositeIdealToIncidencePushforward_epi
    {B D T : Scheme.{0}} (j : B ⟶ D) (i : D ⟶ T)
    [IsClosedImmersion i] :
    Epi (originalCompositeIdealToIncidencePushforward j i) := by
  let F := Scheme.Modules.pushforward i
  let f := structureSheafMap i
  let g := F.map (structureSheafMap j)
  letI : Epi f := ArithCoh.DRR.Divisor.structureSheafMap_epi i
  haveI : Epi (kernel.map (f ≫ g) g f (𝟙 _) (by simp)) :=
    kernelMap_epi_of_first_epi f g
  rw [originalCompositeIdealToIncidencePushforward_eq_kernelMap j i]
  infer_instance


end ArithCoh.Archimedean
