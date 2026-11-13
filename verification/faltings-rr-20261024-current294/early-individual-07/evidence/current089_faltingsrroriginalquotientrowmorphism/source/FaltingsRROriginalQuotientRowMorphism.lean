import FaltingsRROriginalQuotientDefinitions
import FaltingsRiemannRochBaseChange
import RequestProject.DRR.Divisor.RelativeCartierCore
import RequestProject.DRR.Divisor.SupportedQuotientH1
import RequestProject.ClosedImmersion.PushforwardSectionsCore
import RequestProject.Archimedean.OriginalPullbackUnitNaturality

/-! Exact finite-support component of arithmetic RR.  This file constructs
H0 base change for the original supported restriction quotient using its
actual affine support, and retains the original restriction-unit sections.
It does not assert an unproved global base-change isomorphism of quotient sheaves. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (E : RelEffCartierDivisor C.f)

/-- This coefficient map preserves the original restriction units as a sheaf
map, not merely after taking sections or cohomology. -/
theorem arithmeticOriginalQuotientSheafMap_unit (N : C.X.Modules) :
    (Scheme.Modules.pullback (complexFibreι C σ)).map
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N) ≫
      arithmeticOriginalQuotientSheafMap C σ E N =
    (Scheme.Modules.pullbackPushforwardAdjunction
      (arithmeticComplexSupportInclusion C σ E)).unit.app (complexLine C σ N) := by
  let q := arithmeticComplexSupportInclusion C σ E
  let b := arithmeticComplexSupportFirst C σ E
  let j := complexFibreι C σ
  let η := (Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N
  let ε := (Scheme.Modules.pullbackPushforwardAdjunction E.ι).counit.app
    ((Scheme.Modules.pullback E.ι).obj N)
  let β := arithmeticComplexSupportPullbackIso C σ E
  let adj := Scheme.Modules.pullbackPushforwardAdjunction q
  change (Scheme.Modules.pullback j).map η ≫ adj.homEquiv _ _
    (β.inv.app _ ≫ (Scheme.Modules.pullback b).map ε ≫ β.hom.app N) = adj.unit.app _
  rw [← adj.homEquiv_naturality_left]
  refine Eq.trans ?_ (adj.homEquiv_id ((Scheme.Modules.pullback j).obj N))
  apply congrArg (adj.homEquiv _ _)
  have htri := (Scheme.Modules.pullbackPushforwardAdjunction E.ι).left_triangle_components N
  change (Scheme.Modules.pullback E.ι).map η ≫ ε = 𝟙 _ at htri
  calc
    _ = β.inv.app N ≫ (Scheme.Modules.pullback b).map
        ((Scheme.Modules.pullback E.ι).map η) ≫
          (Scheme.Modules.pullback b).map ε ≫ β.hom.app N := by
      simpa only [Functor.comp_map, Category.assoc] using
        congrArg (fun z => z ≫ (Scheme.Modules.pullback b).map ε ≫ β.hom.app N)
          (β.inv.naturality η)
    _ = β.inv.app N ≫ (Scheme.Modules.pullback b).map
        ((Scheme.Modules.pullback E.ι).map η ≫ ε) ≫ β.hom.app N := by
      simp only [Functor.map_comp, Category.assoc]
    _ = 𝟙 _ := by
      rw [htri]
      have hi : (Scheme.Modules.pullback b).map
          (𝟙 ((Scheme.Modules.pullback E.ι).obj ((𝟭 C.X.Modules).obj N))) =
          𝟙 ((Scheme.Modules.pullback E.ι ⋙ Scheme.Modules.pullback b).obj N) :=
        CategoryTheory.Functor.map_id (Scheme.Modules.pullback b)
          ((Scheme.Modules.pullback E.ι).obj ((𝟭 C.X.Modules).obj N))
      calc
        _ = β.inv.app N ≫
            (𝟙 ((Scheme.Modules.pullback E.ι ⋙ Scheme.Modules.pullback b).obj N) ≫
              β.hom.app N) :=
          congrArg (fun k => β.inv.app N ≫ (k ≫ β.hom.app N)) hi
        _ = β.inv.app N ≫ β.hom.app N :=
          congrArg (fun k => β.inv.app N ≫ k) (Category.id_comp (β.hom.app N))
        _ = 𝟙 _ := (β.app N).inv_hom_id

/-- The actual map into the original complex insertion kernel. Its existence
uses the proved restriction-unit square, not a kernel base-change assumption. -/
def arithmeticOriginalKernelSheafMap (N : C.X.Modules) :
    complexLine C σ (twistDown E.ι N) ⟶
      twistDown (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N) :=
  kernel.lift
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (arithmeticComplexSupportInclusion C σ E)).unit.app (complexLine C σ N))
    ((Scheme.Modules.pullback (complexFibreι C σ)).map (insertionSequence E.ι N).f)
    (by
      rw [← arithmeticOriginalQuotientSheafMap_unit C σ E N, ← Category.assoc,
        ← Functor.map_comp]
      change (Scheme.Modules.pullback (complexFibreι C σ)).map
        ((insertionSequence E.ι N).f ≫ (insertionSequence E.ι N).g) ≫
          arithmeticOriginalQuotientSheafMap C σ E N = 0
      rw [(insertionSequence E.ι N).zero, Functor.map_zero, zero_comp])

@[reassoc (attr := simp)]
theorem arithmeticOriginalKernelSheafMap_inclusion (N : C.X.Modules) :
    arithmeticOriginalKernelSheafMap C σ E N ≫
      (insertionSequence (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)).f =
    (Scheme.Modules.pullback (complexFibreι C σ)).map (insertionSequence E.ι N).f :=
  kernel.lift_ι _ _ _

/-- Literal morphism between the original pulled insertion sequence and
original supported complex insertion sequence. Neither H1 is removed. -/
def arithmeticOriginalInsertionSheafMorphism (N : C.X.Modules) :
    (insertionSequence E.ι N).map (Scheme.Modules.pullback (complexFibreι C σ)) ⟶
      insertionSequence (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N) where
  τ₁ := arithmeticOriginalKernelSheafMap C σ E N
  τ₂ := 𝟙 _
  τ₃ := arithmeticOriginalQuotientSheafMap C σ E N
  comm₁₂ := by simp only [ShortComplex.map_f, Category.comp_id,
    arithmeticOriginalKernelSheafMap_inclusion]
  comm₂₃ := by simpa only [ShortComplex.map_g, Category.id_comp] using
    (arithmeticOriginalQuotientSheafMap_unit C σ E N).symm

#check arithmeticOriginalInsertionSheafMorphism
#print axioms arithmeticOriginalQuotientSheafMap_unit
#print axioms arithmeticOriginalKernelSheafMap
#print axioms arithmeticOriginalInsertionSheafMorphism
end ArithCoh.Faltings.RiemannRochConstruction
