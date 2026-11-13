import RequestProject.Archimedean.ThetaFamily.OriginalInsertionPullbackComparison
import RequestProject.DRR.Divisor.InsertionSupportedQuotient
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# The original insertion quotient and short-complex pullback comparison

The quotient is obtained from the inclusion-normalized original kernel
comparison by the actual cokernel comparison for scheme-module pullback.
Pullback preserves cokernels because it is the actual left adjoint; no
preservation of kernels is assumed. The supported quotient projections
remain the original pullback/pushforward units.

This owner constructs only the quotient comparison, its projection equation,
and the resulting isomorphism of the two original short complexes on the
same target scheme. It has no cohomology, determinant, or vanishing premise.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {P X B Y : Scheme.{0}}
  (q : P ⟶ X) (b : P ⟶ B) (j : X ⟶ Y) (s : B ⟶ Y)
  [IsClosedImmersion s] [IsClosedImmersion q]
  (h : q ≫ j = b ≫ s)
  [IsIso (originalClosedIdealPullbackMap q b j s h)]
  (M : Y.Modules)
  (hI : LocallyRankOne s.ker.toModules) (hM : LocallyRankOne M)
  (hJ : LocallyRankOne q.ker.toModules)
  (hN : LocallyRankOne ((Scheme.Modules.pullback j).obj M))
  {ι : Type} (U : ι → Y.Opens)
  (A : ∀ i, ModuleTrivialOn s.ker.toModules (U i))
  (C : ∀ i, ModuleTrivialOn M (U i)) (hU : (⨆ i, U i) = ⊤)

local notation "F" => Scheme.Modules.pullback j
local notation "N" => CategoryTheory.Functor.obj (Scheme.Modules.pullback j) M
local notation "S" => insertionSequence s M
local notation "T" => insertionSequence q N
local notation "κ" => originalInsertionPullbackIso q b j s h M hI hM hJ hN U A C hU

/-- The literal supported quotient comparison induced by the same normalized
insertion-kernel isomorphism and the actual pullback cokernel comparison. -/
def originalInsertionPullbackQuotientIso :
    (F).obj (restrictQuot s M) ≅ restrictQuot q N :=
  (F).mapIso (insertionSupportedQuotientIso s M hM).symm ≪≫
    PreservesCokernel.iso F (S).f ≪≫
    cokernel.mapIso ((F).map (S).f) (T).f κ (Iso.refl N)
      (by simpa only [Iso.refl_hom, Category.comp_id] using
        (originalInsertionPullbackIso_inclusion q b j s h M hI hM hJ hN U A C hU).symm) ≪≫
    insertionSupportedQuotientIso q N hN

/-- The quotient comparison preserves the original unit/quotient maps.
This is proved from the actual cokernel projections, not supplied as data. -/
theorem originalInsertionPullbackQuotientIso_projection :
    (F).map (S).g ≫
        (originalInsertionPullbackQuotientIso q b j s h M hI hM hJ hN U A C hU).hom =
      (T).g := by
  let e0 := insertionSupportedQuotientIso s M hM
  let e1 := PreservesCokernel.iso F (S).f
  let e2 := cokernel.mapIso ((F).map (S).f) (T).f κ (Iso.refl N)
    (by simpa only [Iso.refl_hom, Category.comp_id] using
      (originalInsertionPullbackIso_inclusion q b j s h M hI hM hJ hN U A C hU).symm)
  let e3 := insertionSupportedQuotientIso q N hN
  have h0 : (S).g ≫ e0.inv = cokernel.π (S).f := by
    have h0' : cokernel.π (S).f ≫ e0.hom = (S).g :=
      insertionSupportedQuotientIso_π s M hM
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      congrArg (fun z => z ≫ e0.inv) h0'.symm
  have h1 : (F).map (cokernel.π (S).f) ≫ e1.hom = cokernel.π ((F).map (S).f) :=
    PreservesCokernel.π_iso_hom F (S).f
  have h2 : cokernel.π ((F).map (S).f) ≫ e2.hom = cokernel.π (T).f := by
    simp only [e2, cokernel.mapIso_hom, Iso.refl_hom, cokernel.map,
      cokernel.π_desc]
    exact Category.id_comp _
  calc
    _ = (F).map (S).g ≫ (F).map e0.inv ≫ e1.hom ≫ e2.hom ≫ e3.hom := by
      simp only [originalInsertionPullbackQuotientIso, Iso.trans_hom,
        Functor.mapIso_hom, Iso.symm_hom] <;> rfl
    _ = (F).map ((S).g ≫ e0.inv) ≫ e1.hom ≫ e2.hom ≫ e3.hom := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (F).map (cokernel.π (S).f) ≫ e1.hom ≫ e2.hom ≫ e3.hom := by rw [h0]
    _ = cokernel.π ((F).map (S).f) ≫ e2.hom ≫ e3.hom := by
      simpa only [Category.assoc] using congrArg (fun z => z ≫ e2.hom ≫ e3.hom) h1
    _ = cokernel.π (T).f ≫ e3.hom := by
      simpa only [Category.assoc] using congrArg (fun z => z ≫ e3.hom) h2
    _ = (T).g := insertionSupportedQuotientIso_π q N hN

/-- An isomorphism of the actual pulled insertion complex with the actual
point insertion complex, with identity on the unchanged pulled coefficient.
This is the exact same-scheme row comparison needed for connecting-map
naturality; no cohomology comparison is introduced here. -/
def originalInsertionPullbackShortComplexIso : (S).map F ≅ T :=
  ShortComplex.isoMk κ (Iso.refl N)
    (originalInsertionPullbackQuotientIso q b j s h M hI hM hJ hN U A C hU)
    (by simpa only [Iso.refl_hom, Category.comp_id] using
      originalInsertionPullbackIso_inclusion q b j s h M hI hM hJ hN U A C hU)
    (by simpa only [Iso.refl_hom, Category.id_comp] using
      (originalInsertionPullbackQuotientIso_projection q b j s h M hI hM hJ hN U A C hU).symm)

end ArithCoh.Archimedean.ThetaFamily
