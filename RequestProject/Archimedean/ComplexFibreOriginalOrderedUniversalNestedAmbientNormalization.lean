import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalNestedIdealExact
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalClosedSectionIdealIso

/-!
# Normalize the ACTUAL original nested-ideal map by its ambient inclusion

The old M2a-2 frontier compared two maps ID.toModules→I1.toModules.
Before calculating Cartier generators, identify EXACTLY what the
nested-ideal first arrow does on the original ambient structure sheaf.

For arbitrary genuine scheme morphisms B -j→ D -i→ T, the original
nested sequence was constructed from the first three kernel maps of
the Mathlib kernel–cokernel exact sequence of
  O_T → i_*O_D → (j≫i)_*O_B.
Its first arrow is kernel.map followed by the genuine composite
structure-sheaf kernel iso. The defining kernel.map square therefore
implies, as an equality of actual O_T-MODULE-SHEAF MORPHISMS,
  nested.f ≫ immersionIdealInclusion(j≫i)
    = immersionIdealInclusion(i).

The second relevant issue is the difference between the literal
structure-kernel ideal sheaf of a closed immersion s and the ideal-data
kernel (s.ker).toModules. The canonical isomorphism constructed earlier
from s.toImage DOES commute with their inclusions into O_T:
  imageIdealIso.hom ≫ (s.ker).toModulesι
    = immersionIdealInclusion(s).

Combining the two gives an exact original inclusion-normalization
identity for BOTH tautological insertion orders:
  (nested.f ≫ sectionImageIdealIso.hom) ≫ I1.toModulesι
       = ID.toModulesι.
This is actual map equality on ALL opens, not only a principal
ideal equality, and does not assume the desired second-insertion
kernel comparison.

The OTHER M2a-2 map (productKernelIso≫insertion.f) must still be
proved to have the same ambient composite. Since I1.toModulesι
is monic, equality of those ambient composites will immediately
close the remaining global inclusion obstruction.

This file contains actual-morphism statements; no Lean/Lake
compilation or new branch. U source proof candidates.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

/-- In the genuine composite-kernel exact sequence, the first
arrow is simply inclusion of the smaller original structure
ideal into the larger original structure ideal. Its ambient
composite is literally the smaller ideal's kernel inclusion. -/
theorem originalCompositeNestedIdeal_ambient
    {B D T : Scheme.{0}} (j : B ⟶ D) (i : D ⟶ T) :
    (originalCompositeNestedIdealSequence j i).f ≫
      immersionIdealInclusion (j ≫ i) =
      immersionIdealInclusion i := by
  let F := Scheme.Modules.pushforward i
  let f := structureSheafMap i
  let g := F.map (structureSheafMap j)
  let e := originalCompositeIdealKernelIso j i
  let k := kernel.map f (f ≫ g) (𝟙 _) g (by simp)
  have he : e.hom ≫ kernel.ι (f ≫ g) =
      immersionIdealInclusion (j ≫ i) :=
    originalCompositeIdealKernelIso_inclusion j i
  change (k ≫ e.inv) ≫ immersionIdealInclusion (j ≫ i) =
      kernel.ι f
  calc
    (k ≫ e.inv) ≫ immersionIdealInclusion (j ≫ i) =
      k ≫ (e.inv ≫ (e.hom ≫ kernel.ι (f ≫ g))) := by rw [he]; simp only [Category.assoc]
    _ = k ≫ kernel.ι (f ≫ g) := by rw [Iso.inv_hom_id_assoc]
    _ = kernel.ι f := by simp only [k, kernel.map, kernel.lift_ι, Category.comp_id]

/-- The TRUE closed-immersion image comparison carries the
actual immersion ideal inclusion to the original ideal-DATA
inclusion, with no unnoticed rescaling of its generator. -/
theorem originalClosedImmersion_idealModulesIso_ambient
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsClosedImmersion f] :
    (originalClosedImmersion_idealModulesIso f).hom ≫
      f.ker.toModulesι = immersionIdealInclusion f := by
  let E := originalClosedImmersion_imageStructureIso f
  let ψ := structureSheafMap f.imageι
  have h : structureSheafMap f = ψ ≫ E.hom :=
    (originalClosedImmersion_imageStructureIso_commutes f).symm
  change (kernel.congr (structureSheafMap f) (ψ ≫ E.hom) h ≪≫
      kernelCompMono ψ E.hom).hom ≫ kernel.ι ψ =
    kernel.ι (structureSheafMap f)
  simp only [Iso.trans_hom, Category.assoc,
    kernelCompMono_hom, kernel.congr_hom, kernel.lift_ι]

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The first original nested-ideal insertion, after transport
to the ACTUAL ideal-data sheaf, is precisely the original
double-product ideal's inclusion into the structure sheaf. -/
theorem originalUniversalFirstNested_ambient :
    (((complexFibreOriginalOrderedFirstNestedIdealSequence C σ).f ≫
      (complexFibreOriginalOrderedFirstIdeal_moduleIso C σ).hom) ≫
      (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModulesι) =
    (complexFibreOriginalOrderedDoubleIdeal C σ).toModulesι := by
  let j := complexFibreOriginalOrderedDoubleFirstSection C σ
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  let s := complexFibreOriginalOrderedDoubleSectionFirst C σ
  letI : IsClosedImmersion s :=
    complexFibreOriginalOrderedDoubleSectionFirst_isClosed C σ
  have hj : j ≫ i = s := complexFibreOriginalOrderedDoubleFirstSection_fac C σ
  rw [Category.assoc, originalClosedImmersion_idealModulesIso_ambient]
  change (originalCompositeNestedIdealSequence j i).f ≫ immersionIdealInclusion s =
    (complexFibreOriginalOrderedDoubleIdeal C σ).toModulesι
  rw [← hj]
  exact originalCompositeNestedIdeal_ambient j i

/-- The exact reverse original section-insertion row is
normalized by the SAME genuine product-ideal inclusion,
independently of the ordering of its two section factors. -/
theorem originalUniversalSecondNested_ambient :
    (((complexFibreOriginalOrderedSecondNestedIdealSequence C σ).f ≫
      (complexFibreOriginalOrderedSecondIdeal_moduleIso C σ).hom) ≫
      (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModulesι) =
    (complexFibreOriginalOrderedDoubleIdeal C σ).toModulesι := by
  let j := complexFibreOriginalOrderedDoubleSecondSection C σ
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  let s := complexFibreOriginalOrderedDoubleSectionSecond C σ
  letI : IsClosedImmersion s :=
    complexFibreOriginalOrderedDoubleSectionSecond_isClosed C σ
  have hj : j ≫ i = s := complexFibreOriginalOrderedDoubleSecondSection_fac C σ
  rw [Category.assoc, originalClosedImmersion_idealModulesIso_ambient]
  change (originalCompositeNestedIdealSequence j i).f ≫ immersionIdealInclusion s =
    (complexFibreOriginalOrderedDoubleIdeal C σ).toModulesι
  rw [← hj]
  exact originalCompositeNestedIdeal_ambient j i

end ArithCoh.Archimedean
