import FaltingsPrimeHorizontalSupportAttachment
import RequestProject.Archimedean.OrderedFamily.IteratedSectionQuotient
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Data.List.OfFn

/-! CHECKED COMPONENT SOURCE. The actual prime-support ordered inclusion factors through the
actual insertion kernel. The map is kernel.lift of the literal inclusion, not
an arbitrary line/cohomology isomorphism. Quotient invertibility and metric
identification are separate obligations, not assumptions in this file. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Archimedean.OrderedFamily
open scoped Classical
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)

attribute [local instance] coordinateAlgebra
local instance orderedPrimeGenericField : Field (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_field C E
local instance orderedPrimeGenericFinite : FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance orderedPrimeGenericSeparable : Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E

/-- An ordering of precisely the accepted actual components. -/
def primeHorizontalOrderedPoints : List (FamilySection (complexFibreMap C σ)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  let I := primeHorizontalPointIndex K (primeHorizontalGenericField C E)
  letI : Fintype I := Fintype.ofFinite I
  exact List.ofFn fun j : Fin (Fintype.card I) =>
    primeHorizontalOriginalPoint C E σ ((Fintype.equivFin I).symm j)

private theorem primeHorizontalOriginalPoint_mem_ordered :
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ i : primeHorizontalPointIndex K (primeHorizontalGenericField C E),
      primeHorizontalOriginalPoint C E σ i ∈ primeHorizontalOrderedPoints C E σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) :=
    Fintype.ofFinite _
  try dsimp only
  intro i
  apply List.mem_ofFn.mpr
  exact ⟨(Fintype.equivFin _ i), by simp⟩

/-- Original kernel inclusions are killed by every point restriction in their
literal list. This is just the adjunction unit naturality and kernel condition. -/
private theorem primeOrderedInclusion_restriction_zero
    (N : (complexFibre C σ).Modules)
    (ss : List (FamilySection (complexFibreMap C σ))) :
    ∀ p ∈ ss, iteratedInclusion (complexFibreMap C σ) N ss ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app N) = 0 := by
  induction ss with
  | nil => intro p hp; exact False.elim (List.not_mem_nil hp)
  | cons s ss ih =>
      intro p hp
      rcases List.mem_cons.mp hp with h | h
      · subst p
        let j := iteratedInclusion (complexFibreMap C σ) N ss
        have hn := (Scheme.Modules.pullbackPushforwardAdjunction s.val).unit.naturality j
        change j ≫ (Scheme.Modules.pullbackPushforwardAdjunction s.val).unit.app N =
          (Scheme.Modules.pullbackPushforwardAdjunction s.val).unit.app
            (iteratedKernel (complexFibreMap C σ) N ss) ≫
              (Scheme.Modules.pushforward s.val).map
                ((Scheme.Modules.pullback s.val).map j) at hn
        rw [iteratedInclusion_cons, Category.assoc, hn, ← Category.assoc]
        have hz : (insertionSequence s.val
            (iteratedKernel (complexFibreMap C σ) N ss)).f ≫
            (Scheme.Modules.pullbackPushforwardAdjunction s.val).unit.app
              (iteratedKernel (complexFibreMap C σ) N ss) = 0 :=
          (insertionSequence s.val (iteratedKernel (complexFibreMap C σ) N ss)).zero
        exact (congrArg (fun t => t ≫ (Scheme.Modules.pushforward s.val).map
          ((Scheme.Modules.pullback s.val).map j)) hz).trans zero_comp
      · rw [iteratedInclusion_cons, Category.assoc, ih p h, comp_zero]

private theorem primeOrderedInclusion_point_pullback_zero
    (N : (complexFibre C σ).Modules)
    (ss : List (FamilySection (complexFibreMap C σ)))
    (p : FamilySection (complexFibreMap C σ)) (hp : p ∈ ss) :
    (Scheme.Modules.pullback p.val).map
      (iteratedInclusion (complexFibreMap C σ) N ss) = 0 := by
  let j := iteratedInclusion (complexFibreMap C σ) N ss
  let adj := Scheme.Modules.pullbackPushforwardAdjunction p.val
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homAddEquiv_zero, Adjunction.homEquiv_unit]
  have hn := adj.unit.naturality j
  change j ≫ adj.unit.app N = adj.unit.app _ ≫
    (Scheme.Modules.pushforward p.val).map ((Scheme.Modules.pullback p.val).map j) at hn
  rw [← hn]
  exact primeOrderedInclusion_restriction_zero C σ N ss p hp

private def primeActualSupportSplit :
    letI : Algebra K ℂ := σ.toAlgebra
    (∐ fun _ : primeHorizontalPointIndex K (primeHorizontalGenericField C E) ↦
      Spec (CommRingCat.of ℂ)) ≅ arithmeticComplexSupport C σ E := by
  letI : Algebra K ℂ := σ.toAlgebra
  exact primeHorizontalOriginalSupportSplit C E σ ≪≫ primeHorizontalActualSupportIso C E σ

private def primeActualSupportComponent :
    letI : Algebra K ℂ := σ.toAlgebra
    primeHorizontalPointIndex K (primeHorizontalGenericField C E) →
      (Spec (CommRingCat.of ℂ) ⟶ arithmeticComplexSupport C σ E) := by
  letI : Algebra K ℂ := σ.toAlgebra
  try dsimp only
  intro i
  exact Sigma.ι (fun _ : primeHorizontalPointIndex K (primeHorizontalGenericField C E) ↦
    Spec (CommRingCat.of ℂ)) i ≫ (primeActualSupportSplit C E σ).hom

private theorem primeActualSupportComponent_inclusion :
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ i : primeHorizontalPointIndex K (primeHorizontalGenericField C E),
      primeActualSupportComponent C E σ i ≫ arithmeticComplexSupportInclusion C σ E =
        (primeHorizontalOriginalPoint C E σ i).val := by
  letI : Algebra K ℂ := σ.toAlgebra
  try dsimp only
  intro i
  simpa only [primeActualSupportComponent, primeActualSupportSplit,
    Iso.trans_hom, Category.assoc] using primeHorizontalActualSupport_component C E σ i

/-- Joint detection on the ACTUAL split support, using ordinary sheaf section
extensionality on its component open cover. There is no cohomology premise. -/
private theorem primeActualSupport_map_zero
    {M P : (arithmeticComplexSupport C σ E).Modules} (f : M ⟶ P) :
    letI : Algebra K ℂ := σ.toAlgebra
    (∀ i : primeHorizontalPointIndex K (primeHorizontalGenericField C E),
      (Scheme.Modules.pullback (primeActualSupportComponent C E σ i)).map f = 0) → f = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  try dsimp only
  intro hf
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  change f.app U s = 0
  apply P.isSheaf.section_ext
  intro x hx
  obtain ⟨y, hy⟩ := (primeActualSupportSplit C E σ).hom.homeomorph.surjective x
  change (primeActualSupportSplit C E σ).hom y = x at hy
  obtain ⟨⟨i, z⟩, hz⟩ := (AlgebraicGeometry.sigmaMk
    (fun _ : primeHorizontalPointIndex K (primeHorizontalGenericField C E) ↦
      Spec (CommRingCat.of ℂ))).surjective y
  let m := primeActualSupportComponent C E σ i
  haveI : IsOpenImmersion m := by dsimp [m, primeActualSupportComponent]; infer_instance
  have hmz : m z = x := by
    change (primeActualSupportSplit C E σ).hom
      (Sigma.ι (fun _ : primeHorizontalPointIndex K (primeHorizontalGenericField C E) ↦
        Spec (CommRingCat.of ℂ)) i z) = x
    rw [← AlgebraicGeometry.sigmaMk_mk, hz, hy]
  let V := m ''ᵁ (m ⁻¹ᵁ U)
  have hVU : V ≤ U := m.image_preimage_le U
  refine ⟨V, hVU, ?_, ?_⟩
  · refine ⟨z, ?_, hmz⟩
    change m z ∈ U
    exact hmz.symm ▸ hx
  · have hr : (Scheme.Modules.restrictFunctor m).map f = 0 := by
      apply (cancel_mono ((Scheme.Modules.restrictFunctorIsoPullback m).app P).hom).1
      have hn := (Scheme.Modules.restrictFunctorIsoPullback m).hom.naturality f
      change (Scheme.Modules.restrictFunctor m).map f ≫
          ((Scheme.Modules.restrictFunctorIsoPullback m).app P).hom =
        ((Scheme.Modules.restrictFunctorIsoPullback m).app M).hom ≫
          (Scheme.Modules.pullback m).map f at hn
      have hz : (Scheme.Modules.pullback m).map f = 0 := hf i
      exact hn.trans ((congrArg (fun g =>
        ((Scheme.Modules.restrictFunctorIsoPullback m).app M).hom ≫ g) hz).trans
          (comp_zero.trans zero_comp.symm))
    have hs := congrArg (fun g => g.app (m ⁻¹ᵁ U)
      (M.presheaf.map (homOfLE hVU).op s)) hr
    change f.app V (M.presheaf.map (homOfLE hVU).op s) = 0 at hs
    have hn := congrArg (fun g => g s) (f.mapPresheaf.naturality (homOfLE hVU).op)
    change f.app V (M.presheaf.map (homOfLE hVU).op s) =
      P.presheaf.map (homOfLE hVU).op (f.app U s) at hn
    change P.presheaf.map (homOfLE hVU).op (f.app U s) =
      P.presheaf.map (homOfLE hVU).op 0
    rw [map_zero]
    exact hn.symm.trans hs

/-- Every actual support component kills the pullback of the literal ordered
inclusion, so its original supported restriction unit kills that inclusion. -/
private theorem primeHorizontalOrderedInclusion_unit_zero
    (N : (complexFibre C σ).Modules) :
    iteratedInclusion (complexFibreMap C σ) N (primeHorizontalOrderedPoints C E σ) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction
        (arithmeticComplexSupportInclusion C σ E)).unit.app N = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  let q := arithmeticComplexSupportInclusion C σ E
  let j := iteratedInclusion (complexFibreMap C σ) N (primeHorizontalOrderedPoints C E σ)
  have hq : (Scheme.Modules.pullback q).map j = 0 := by
    apply primeActualSupport_map_zero C E σ
    intro i
    let m := primeActualSupportComponent C E σ i
    let e := Scheme.Modules.pullbackComp m q
    have hp : (Scheme.Modules.pullback (m ≫ q)).map j = 0 := by
      rw [primeActualSupportComponent_inclusion C E σ i]
      exact primeOrderedInclusion_point_pullback_zero C σ N _ _
        (primeHorizontalOriginalPoint_mem_ordered C E σ i)
    apply (cancel_mono (e.app N).hom).1
    have hn := e.hom.naturality j
    change (Scheme.Modules.pullback m).map ((Scheme.Modules.pullback q).map j) ≫
      (e.app N).hom = (e.app _).hom ≫ (Scheme.Modules.pullback (m ≫ q)).map j at hn
    rw [hn, hp, comp_zero, zero_comp]
  have hn := (Scheme.Modules.pullbackPushforwardAdjunction q).unit.naturality j
  change j ≫ (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app N =
    (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app _ ≫
      (Scheme.Modules.pushforward q).map ((Scheme.Modules.pullback q).map j) at hn
  rw [hn, hq, CategoryTheory.Functor.map_zero, comp_zero]

/-- The required concrete ordered-kernel map, fixed by the original inclusion. -/
def primeHorizontalOrderedKernelMap (N : (complexFibre C σ).Modules) :
    iteratedKernel (complexFibreMap C σ) N (primeHorizontalOrderedPoints C E σ) ⟶
      twistDown (arithmeticComplexSupportInclusion C σ E) N :=
  kernel.lift _ (iteratedInclusion (complexFibreMap C σ) N
    (primeHorizontalOrderedPoints C E σ)) (primeHorizontalOrderedInclusion_unit_zero C E σ N)

@[reassoc] theorem primeHorizontalOrderedKernelMap_inclusion
    (N : (complexFibre C σ).Modules) :
    primeHorizontalOrderedKernelMap C E σ N ≫
      (insertionSequence (arithmeticComplexSupportInclusion C σ E) N).f =
        iteratedInclusion (complexFibreMap C σ) N (primeHorizontalOrderedPoints C E σ) :=
  kernel.lift_ι _ _ _

/-- The exact quotient map induced by that same inclusion, before the separate
finite-support rank argument proves invertibility. -/
def primeHorizontalOrderedQuotientMap (N : (complexFibre C σ).Modules) :
    cokernel (iteratedInclusion (complexFibreMap C σ) N
      (primeHorizontalOrderedPoints C E σ)) ⟶
      restrictQuot (arithmeticComplexSupportInclusion C σ E) N :=
  cokernel.desc _ ((Scheme.Modules.pullbackPushforwardAdjunction
    (arithmeticComplexSupportInclusion C σ E)).unit.app N)
    (primeHorizontalOrderedInclusion_unit_zero C E σ N)

@[reassoc] theorem primeHorizontalOrderedQuotientMap_projection
    (N : (complexFibre C σ).Modules) :
    cokernel.π (iteratedInclusion (complexFibreMap C σ) N
      (primeHorizontalOrderedPoints C E σ)) ≫ primeHorizontalOrderedQuotientMap C E σ N =
        (insertionSequence (arithmeticComplexSupportInclusion C σ E) N).g :=
  cokernel.π_desc _ _ _

/-- Monicity follows from the checked original composite inclusion. -/
instance primeHorizontalOrderedKernelMap_mono (N : (complexFibre C σ).Modules) :
    Mono (primeHorizontalOrderedKernelMap C E σ N) := by
  letI : Mono (iteratedInclusion (complexFibreMap C σ) N
      (primeHorizontalOrderedPoints C E σ)) :=
    iteratedInclusion_mono (complexFibreMap C σ) N (primeHorizontalOrderedPoints C E σ)
  exact mono_of_mono_fac (primeHorizontalOrderedKernelMap_inclusion C E σ N)

/-- The quotient map is genuinely epi because its projection is the original
closed-support restriction unit. This does not assert H0 surjectivity. -/
theorem primeHorizontalOrderedQuotientMap_epi
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) :
    Epi (primeHorizontalOrderedQuotientMap C E σ N) := by
  letI : Epi (insertionSequence (arithmeticComplexSupportInclusion C σ E) N).g :=
    closedImmersion_unit_epi (arithmeticComplexSupportInclusion C σ E) N hN
  exact epi_of_epi_fac (primeHorizontalOrderedQuotientMap_projection C E σ N)

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedKernelMap
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedKernelMap_inclusion
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedQuotientMap
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedQuotientMap_projection
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedKernelMap_mono
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedQuotientMap_epi
