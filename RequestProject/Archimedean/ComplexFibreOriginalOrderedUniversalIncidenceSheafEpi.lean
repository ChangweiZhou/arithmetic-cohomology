import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalCompositeKernelEpi
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIncidenceSheafMapCoordinates
import RequestProject.DRR.Divisor.ClosedUnitEpi
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# Global original incidence ideal restriction is EPI via categorical composition exactness

Previous source defines the ACTUAL morphism of O_T-module sheaves
    I(j≫i) → i_* I(j)
for a composable pair of real scheme morphisms B-j→D-i→T.
Its composite with the actual inclusion i_*I(j)→i_*O_D
is the literal original structure-sheaf restriction
    I(j≫i)→O_T→i_*O_D.

Pinned Mathlib's kernel–cokernel sequence proves that when
f:O_T→i_*O_D is epi (TRUE for a closed immersion i), the
canonical composite-kernel map

    ker(f≫g) → ker(g),   g=i_*(O_D→j_*O_B),

is an epimorphism. The preceding source specializes this
to the ACTUAL universal ordered double divisor in both
insertion orders.

This file performs the remaining CATEGORICAL CONJUGACY:
the original global incidence restriction is exactly the
canonical composite-kernel map transported across
*the actual structure-sheaf composition isomorphism* and
*the actual preserved-kernel isomorphism*. It proves the
comparison by composing with the true kernel inclusion
i_*I(j)↪i_*O_D; monicity makes the arrow unique.

Therefore the GENUINE original incidence ideal morphism is
an EPI for the original double closed immersion. No
local choice, no artificial isomorphism/flatness hypothesis,
and no replacement for the genuine sheaf carriers is used.

Still missing: identify the kernel of this epic sheaf map
with the ACTUAL product ideal I1I2 and transport the
cokernel quotient to the finite-supported sheaf line.
The original degree-two flatness result is NOT claimed by
this source.

No Lean/Lake/CI; original branch only. All source U.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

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
  have h : structureSheafMap (j ≫ i) = f ≫ g ≫ e.hom :=
    originalStructureSheafMap_comp j i
  exact kernel.congr (structureSheafMap (j ≫ i)) (f ≫ g ≫ e.hom) h ≪≫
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
          simp only [Category.assoc, p, immersionIdealInclusion,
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

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The ACTUAL original first tautological ideal-to-incidence
pushforward sheaf map is an epimorphism on T. This is a
geometric theorem, not a conditional statement about an
abstract chosen quotient. -/
theorem complexFibreOriginalOrderedFirstIdealToIncidence_epi :
    Epi (complexFibreOriginalOrderedFirstIdealToIncidence C σ) := by
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  let j := complexFibreOriginalOrderedDoubleFirstSection C σ
  letI : IsClosedImmersion i :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  have hfac : j ≫ i =
      complexFibreOriginalOrderedDoubleSectionFirst C σ :=
    complexFibreOriginalOrderedDoubleFirstSection_fac C σ
  rw [← hfac]
  exact originalCompositeIdealToIncidencePushforward_epi j i

/-- The reverse genuine original second section ideal-to-
incidence pushforward map is likewise an epic O_T sheaf
morphism, including nonreduced diagonal parameter points. -/
theorem complexFibreOriginalOrderedSecondIdealToIncidence_epi :
    Epi (complexFibreOriginalOrderedSecondIdealToIncidence C σ) := by
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  let j := complexFibreOriginalOrderedDoubleSecondSection C σ
  letI : IsClosedImmersion i :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  have hfac : j ≫ i =
      complexFibreOriginalOrderedDoubleSectionSecond C σ :=
    complexFibreOriginalOrderedDoubleSecondSection_fac C σ
  rw [← hfac]
  exact originalCompositeIdealToIncidencePushforward_epi j i

end ArithCoh.Archimedean
