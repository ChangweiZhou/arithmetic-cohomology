import FaltingsPrimeHorizontalOrderedKernel
import RequestProject.Archimedean.ComplexPointInsertion.DistinctPointKernelSwap
import RequestProject.DRR.Divisor.InsertionSupportedQuotient
import Mathlib.Data.List.FinRange

/-! The inverse of the SAME original ordered-kernel map. The only geometric
input beyond the checked actual support is the existing distinct-point cross
restriction isomorphism. The local recursion factors the original support
kernel inclusion, and no rank, cohomology or metric premise is introduced. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical

local macro "actualSupportComponent%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernel
    `ArithCoh.Faltings.RiemannRochConstruction.primeActualSupportComponent)
local macro "actualSupportComponentInclusion%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernel
    `ArithCoh.Faltings.RiemannRochConstruction.primeActualSupportComponent_inclusion)

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)

attribute [local instance] coordinateAlgebra
local instance isoPrimeGenericField : Field (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_field C E
local instance isoPrimeGenericFinite : FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance isoPrimeGenericSeparable : Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E

private theorem primeHorizontalOrderedPoints_nodup :
    (primeHorizontalOrderedPoints C E σ).Nodup := by
  letI : Algebra K ℂ := σ.toAlgebra
  let I := primeHorizontalPointIndex K (primeHorizontalGenericField C E)
  letI : Fintype I := Fintype.ofFinite I
  apply List.nodup_ofFn.mpr
  exact (primeHorizontalOriginalPoint_injective C E σ).comp
    (Fintype.equivFin I).symm.injective

/-- The accepted one-point cross-restriction result, applied successively to
this tail inclusion. It makes no choice of comparison map. -/
private theorem primeOrderedTailCross_isIso
    (N : (complexFibre C σ).Modules)
    (p : FamilySection (complexFibreMap C σ))
    (ss : List (FamilySection (complexFibreMap C σ))) (hp : p ∉ ss) :
    IsIso (((Scheme.Modules.pullback p.val) ⋙ Scheme.Modules.pushforward p.val).map
      (iteratedInclusion (complexFibreMap C σ) N ss)) := by
  induction ss with
  | nil =>
      change IsIso (((Scheme.Modules.pullback p.val) ⋙
        Scheme.Modules.pushforward p.val).map (𝟙 N))
      rw [CategoryTheory.Functor.map_id]
      infer_instance
  | cons s ss ih =>
      have hps : p.val ≠ s.val := by
        intro h
        exact hp (List.mem_cons.mpr (Or.inl (Subtype.ext h)))
      have hpt : p ∉ ss := fun h => hp (List.mem_cons_of_mem s h)
      let F := Scheme.Modules.pullback p.val ⋙ Scheme.Modules.pushforward p.val
      letI : IsIso (F.map (iteratedInclusion (complexFibreMap C σ) N ss)) := ih hpt
      letI : IsIso (F.map (insertionSequence s.val
          (iteratedKernel (complexFibreMap C σ) N ss)).f) :=
        DistinctPointKernelSwap.crossRestriction_isIso (complexFibreMap C σ)
          p.val s.val p.property s.property hps
          (iteratedKernel (complexFibreMap C σ) N ss)
      change IsIso (F.map ((insertionSequence s.val
        (iteratedKernel (complexFibreMap C σ) N ss)).f ≫
          iteratedInclusion (complexFibreMap C σ) N ss))
      rw [F.map_comp]
      infer_instance

/-- The original support-kernel inclusion restricts to zero at every original
component. The proof uses its kernel condition and actual pullback pasting. -/
private theorem primeActualKernel_point_zero
    (N : (complexFibre C σ).Modules) :
    ∀ p ∈ primeHorizontalOrderedPoints C E σ,
      (insertionSequence (arithmeticComplexSupportInclusion C σ E) N).f ≫
        (Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app N = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  let I := primeHorizontalPointIndex K (primeHorizontalGenericField C E)
  letI : Fintype I := Fintype.ofFinite I
  intro p hp
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hp
  let a := (Fintype.equivFin I).symm j
  have hpa : primeHorizontalOriginalPoint C E σ a = p := hj
  let q := arithmeticComplexSupportInclusion C σ E
  let A := twistDown q N
  let t : A ⟶ N := (insertionSequence q N).f
  let m := actualSupportComponent% C E σ a
  have hm : m ≫ q = p.val :=
    (actualSupportComponentInclusion% C E σ a).trans (congrArg Subtype.val hpa)
  have hq : (Scheme.Modules.pullback q).map t = 0 := by
    let adj := Scheme.Modules.pullbackPushforwardAdjunction q
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homAddEquiv_zero, Adjunction.homEquiv_unit]
    have hn := adj.unit.naturality t
    change t ≫ adj.unit.app N = adj.unit.app A ≫
      (Scheme.Modules.pushforward q).map ((Scheme.Modules.pullback q).map t) at hn
    rw [← hn]
    exact (insertionSequence q N).zero
  have hpull : (Scheme.Modules.pullback p.val).map t = 0 := by
    rw [← hm]
    let e := Scheme.Modules.pullbackComp m q
    apply (cancel_epi (e.app A).hom).1
    have hn := e.hom.naturality t
    change (Scheme.Modules.pullback m).map ((Scheme.Modules.pullback q).map t) ≫
        (e.app N).hom = (e.app A).hom ≫
          (Scheme.Modules.pullback (m ≫ q)).map t at hn
    exact hn.symm.trans (by rw [hq, Functor.map_zero, zero_comp, comp_zero])
  have hn := (Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.naturality t
  change t ≫ (Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app N =
    (Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app A ≫
      (Scheme.Modules.pushforward p.val).map ((Scheme.Modules.pullback p.val).map t) at hn
  exact hn.trans (by rw [hpull, Functor.map_zero, comp_zero])

/-- A private factorization of the ONE original support-kernel inclusion through
any sublist of its actual ordered support. Existing kernel lifts and the checked
cross-restriction isomorphism supply the inverse, not a rank assumption. -/
private def primeActualKernelLift
    (N : (complexFibre C σ).Modules)
    (ss : List (FamilySection (complexFibreMap C σ))) (hss : ss.Nodup)
    (hsub : ∀ p ∈ ss, p ∈ primeHorizontalOrderedPoints C E σ) :
    {v : twistDown (arithmeticComplexSupportInclusion C σ E) N ⟶
        iteratedKernel (complexFibreMap C σ) N ss //
      v ≫ iteratedInclusion (complexFibreMap C σ) N ss =
        (insertionSequence (arithmeticComplexSupportInclusion C σ E) N).f} := by
  induction ss with
  | nil =>
      exact ⟨(insertionSequence (arithmeticComplexSupportInclusion C σ E) N).f,
        Category.comp_id _⟩
  | cons p ss ih =>
      let v := ih (List.nodup_cons.mp hss).2 (fun s hs => hsub s (List.mem_cons_of_mem p hs))
      let j := iteratedInclusion (complexFibreMap C σ) N ss
      let F := Scheme.Modules.pullback p.val ⋙ Scheme.Modules.pushforward p.val
      let a := (Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app
        (iteratedKernel (complexFibreMap C σ) N ss)
      letI : IsIso (F.map j) := primeOrderedTailCross_isIso C σ N p ss
        (List.nodup_cons.mp hss).1
      have hv : v.val ≫ a = 0 := by
        apply (cancel_mono (F.map j)).1
        have hn := (Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.naturality j
        change j ≫ (Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app N =
          a ≫ F.map j at hn
        calc
          (v.val ≫ a) ≫ F.map j = v.val ≫ (a ≫ F.map j) := Category.assoc _ _ _
          _ = v.val ≫ (j ≫ (Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app N) :=
            congrArg (fun k => v.val ≫ k) hn.symm
          _ = (v.val ≫ j) ≫ (Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app N :=
            (Category.assoc _ _ _).symm
          _ = 0 := by
            rw [v.property]
            exact primeActualKernel_point_zero C E σ N p (hsub p (List.mem_cons_self))
          _ = 0 ≫ F.map j := zero_comp.symm
      refine ⟨kernel.lift a v.val hv, ?_⟩
      change kernel.lift a v.val hv ≫ (kernel.ι a ≫ j) = _
      rw [← Category.assoc, kernel.lift_ι]
      exact v.property

/-- The exact checked ordered-kernel map, now with its inclusion-preserving
inverse constructed from the original support kernel. -/
def primeHorizontalOrderedKernelIso (N : (complexFibre C σ).Modules) :
    iteratedKernel (complexFibreMap C σ) N (primeHorizontalOrderedPoints C E σ) ≅
      twistDown (arithmeticComplexSupportInclusion C σ E) N := by
  let v := primeActualKernelLift C E σ N (primeHorizontalOrderedPoints C E σ)
    (primeHorizontalOrderedPoints_nodup C E σ) (fun _ h => h)
  letI : Mono (iteratedInclusion (complexFibreMap C σ) N
      (primeHorizontalOrderedPoints C E σ)) :=
    iteratedInclusion_mono (complexFibreMap C σ) N (primeHorizontalOrderedPoints C E σ)
  refine ⟨primeHorizontalOrderedKernelMap C E σ N, v.val, ?_, ?_⟩
  · apply (cancel_mono (iteratedInclusion (complexFibreMap C σ) N
      (primeHorizontalOrderedPoints C E σ))).1
    rw [Category.assoc, v.property, primeHorizontalOrderedKernelMap_inclusion,
      Category.id_comp]
  · apply (cancel_mono (insertionSequence (arithmeticComplexSupportInclusion C σ E) N).f).1
    rw [Category.assoc, primeHorizontalOrderedKernelMap_inclusion, v.property,
      Category.id_comp]

@[simp] theorem primeHorizontalOrderedKernelIso_hom (N : (complexFibre C σ).Modules) :
    (primeHorizontalOrderedKernelIso C E σ N).hom =
      primeHorizontalOrderedKernelMap C E σ N := rfl

@[reassoc] theorem primeHorizontalOrderedKernelIso_inv_inclusion
    (N : (complexFibre C σ).Modules) :
    (primeHorizontalOrderedKernelIso C E σ N).inv ≫
      iteratedInclusion (complexFibreMap C σ) N (primeHorizontalOrderedPoints C E σ) =
        (insertionSequence (arithmeticComplexSupportInclusion C σ E) N).f :=
  (primeActualKernelLift C E σ N (primeHorizontalOrderedPoints C E σ)
    (primeHorizontalOrderedPoints_nodup C E σ) (fun _ h => h)).property

instance primeHorizontalOrderedKernelMap_isIso (N : (complexFibre C σ).Modules) :
    IsIso (primeHorizontalOrderedKernelMap C E σ N) :=
  inferInstanceAs (IsIso (primeHorizontalOrderedKernelIso C E σ N).hom)

/-- The same actual quotient map is the cokernel map of that normalized kernel
isomorphism, followed by the original supported-quotient comparison. -/
def primeHorizontalOrderedQuotientIso
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) :
    cokernel (iteratedInclusion (complexFibreMap C σ) N
      (primeHorizontalOrderedPoints C E σ)) ≅
        restrictQuot (arithmeticComplexSupportInclusion C σ E) N :=
  cokernel.mapIso _ _ (primeHorizontalOrderedKernelIso C E σ N) (Iso.refl N)
      (by simpa only [Iso.refl_hom, Category.comp_id, primeHorizontalOrderedKernelIso_hom]
        using (primeHorizontalOrderedKernelMap_inclusion C E σ N).symm) ≪≫
    insertionSupportedQuotientIso (arithmeticComplexSupportInclusion C σ E) N hN

@[simp] theorem primeHorizontalOrderedQuotientIso_hom
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) :
    (primeHorizontalOrderedQuotientIso C E σ N hN).hom =
      primeHorizontalOrderedQuotientMap C E σ N := by
  apply (cancel_epi (cokernel.π (iteratedInclusion (complexFibreMap C σ) N
    (primeHorizontalOrderedPoints C E σ)))).1
  simp only [primeHorizontalOrderedQuotientIso, Iso.trans_hom,
    cokernel.mapIso_hom, cokernel.map, cokernel.π_desc_assoc, Iso.refl_hom,
    Category.id_comp, insertionSupportedQuotientIso_π,
    primeHorizontalOrderedQuotientMap_projection]
  try rfl

theorem primeHorizontalOrderedQuotientMap_isIso
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) :
    IsIso (primeHorizontalOrderedQuotientMap C E σ N) := by
  rw [← primeHorizontalOrderedQuotientIso_hom C E σ N hN]
  infer_instance

end ArithCoh.Faltings.RiemannRochConstruction
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedKernelIso
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedKernelIso_hom
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedKernelIso_inv_inclusion
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedKernelMap_isIso
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedQuotientIso_hom
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedQuotientMap_isIso
