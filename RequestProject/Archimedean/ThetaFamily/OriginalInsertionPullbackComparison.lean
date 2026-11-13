import RequestProject.Archimedean.ThetaFamily.OriginalIdealTensorPullbackMultiplication
import RequestProject.Archimedean.ThetaFamily.OriginalIdealTensorKernelIso
import RequestProject.Archimedean.ThetaFamily.OriginalClosedIdealPullbackMap

/-!
# Pullback comparison for the same original insertion kernel

The ideal comparison is the original closed-ideal pullback map itself, once
that same map has been proved invertible. The explicit common genuine frame
cover is used only by the actual adjunction-normalized tensor comparison.
The endpoint preserves the literal original insertion inclusion. No ideal
comparison, inclusion square, quotient comparison, or sequence naturality
is supplied as an independent premise.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Curves
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization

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

/-- The actual insertion-kernel comparison, built from the same original
ideal map and the original tensor-to-kernel isomorphisms. -/
def originalInsertionPullbackIso :
    (Scheme.Modules.pullback j).obj (twistDown s M) ≅
      twistDown q ((Scheme.Modules.pullback j).obj M) :=
  (Scheme.Modules.pullback j).mapIso
      (originalIdealTensorKernelIso s M hI hM).symm ≪≫
    originalTensorPullbackIso j U A C hU ≪≫
    sheafTensorIso (asIso (originalClosedIdealPullbackMap q b j s h))
      (Iso.refl ((Scheme.Modules.pullback j).obj M)) ≪≫
    originalIdealTensorKernelIso q ((Scheme.Modules.pullback j).obj M) hJ hN

/-- The comparison carries the original pulled insertion map to the literal
original target insertion map. Invertibility of the actual ideal map and
genuine rank-one/frame data are the only comparison inputs. -/
theorem originalInsertionPullbackIso_inclusion :
    (originalInsertionPullbackIso q b j s h M hI hM hJ hN U A C hU).hom ≫
        (insertionSequence q ((Scheme.Modules.pullback j).obj M)).f =
      (Scheme.Modules.pullback j).map (insertionSequence s M).f := by
  let F := Scheme.Modules.pullback j
  let N := F.obj M
  let e := originalIdealTensorKernelIso s M hI hM
  let t := originalTensorPullbackIso j U A C hU
  let c := originalClosedIdealPullbackMap q b j s h
  let d := originalIdealTensorKernelIso q N hJ hN
  have hc :
      sheafTensorMap c (𝟙 N) ≫ sheafTensorMap q.ker.toModulesι (𝟙 N) =
        sheafTensorMap
          (F.map s.ker.toModulesι ≫ (pullbackUnitIso j).hom) (𝟙 N) := by
    rw [← sheafTensorMap_comp, Category.id_comp]
    exact congrArg (fun z => sheafTensorMap z (𝟙 N))
      (originalClosedIdealPullbackMap_inclusion q b j s h)
  have hm :
      t.hom ≫ sheafTensorMap c (𝟙 N) ≫ d.hom ≫ (insertionSequence q N).f =
        F.map (e.hom ≫ (insertionSequence s M).f) := by
    rw [show d.hom ≫ (insertionSequence q N).f =
      sheafTensorMap q.ker.toModulesι (𝟙 N) ≫ (sheafTensorLeftUnitIso N).hom from
        originalIdealTensorKernelIso_inclusion q N hJ hN]
    calc
      _ = t.hom ≫
          (sheafTensorMap c (𝟙 N) ≫ sheafTensorMap q.ker.toModulesι (𝟙 N)) ≫
            (sheafTensorLeftUnitIso N).hom := by simp only [Category.assoc]
      _ = t.hom ≫
          sheafTensorMap (F.map s.ker.toModulesι ≫ (pullbackUnitIso j).hom)
            (𝟙 N) ≫ (sheafTensorLeftUnitIso N).hom := by rw [hc]
      _ = F.map (e.hom ≫ (insertionSequence s M).f) :=
        originalIdealTensorPullback_multiplication j s M U A C hU
  calc
    _ = F.map e.inv ≫
        (t.hom ≫ sheafTensorMap c (𝟙 N) ≫ d.hom ≫ (insertionSequence q N).f) := by
      simp only [originalInsertionPullbackIso, Iso.trans_hom, Iso.symm_hom,
        Functor.mapIso_hom, sheafTensorIso, Iso.refl_hom, asIso_hom, Category.assoc] <;> rfl
    _ = F.map e.inv ≫ F.map (e.hom ≫ (insertionSequence s M).f) := by rw [hm]
    _ = F.map (e.inv ≫ e.hom ≫ (insertionSequence s M).f) :=
      (F.map_comp e.inv (e.hom ≫ (insertionSequence s M).f)).symm
    _ = F.map (insertionSequence s M).f := by rw [Iso.inv_hom_id_assoc]

end ArithCoh.Archimedean.ThetaFamily
