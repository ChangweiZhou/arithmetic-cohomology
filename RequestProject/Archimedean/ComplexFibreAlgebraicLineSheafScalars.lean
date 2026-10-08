module

public import RequestProject.Archimedean.ComplexFibreAlgebraicLineSheafEvaluation
public import RequestProject.Archimedean.ComplexFibreHolomorphicLineCohomologyScalars

/-!
# Scalar naturality of actual algebraic-to-holomorphic sheaf evaluation

Geometric constant sections give endomorphisms of the actual algebraic line
sheaf. Their evaluations agree with the intrinsic complex scalar
endomorphisms of the holomorphic sheaf on every open.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.Projective ArithCoh.Geom

namespace ArithCoh.Archimedean

open AffineSchemePoint

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (L : C.X.Modules)

local instance algebraicSheafScalarsPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Evaluation of geometric scalar multiplication is literal multiplication
by the complex constant, on an arbitrary algebraic section domain. -/
theorem complexOpenLineSectionAt_scalar {U V : (complexFibre C σ).Opens}
    (A : ModuleTrivialOn (complexLine C σ L) V) (a : ℂ)
    (s : Γ(complexLine C σ L, U)) (p : ComplexRationalPoint C σ)
    (hpU : p.val default ∈ U) (hpV : p.val default ∈ V) :
    complexOpenLineSectionAt C σ A
        ((affineSectionScalarMap (complexFibreMap C σ) U) a • s) p hpU hpV =
      a * complexOpenLineSectionAt C σ A s p hpU hpV := by
  have hres : resO (inf_le_left : U ⊓ V ≤ U)
      ((affineSectionScalarMap (complexFibreMap C σ) U) a) =
      (affineSectionScalarMap (complexFibreMap C σ) (U ⊓ V)) a :=
    congrArg (fun k => k.hom a)
      (affineSectionScalarMap_restrict (complexFibreMap C σ) (inf_le_left : U ⊓ V ≤ U))
  unfold complexOpenLineSectionAt
  rw [resL_smul, hres, map_smul]
  change sectionEvaluation (complexFibreMap C σ)
    (complexRationalPointLift C σ (U ⊓ V) p ⟨hpU, hpV⟩)
    ((affineSectionScalarMap (complexFibreMap C σ) (U ⊓ V)) a *
      A.e (U ⊓ V) inf_le_right (resL (complexLine C σ L) inf_le_left s)) = _
  rw [show sectionEvaluation (complexFibreMap C σ)
      (complexRationalPointLift C σ (U ⊓ V) p ⟨hpU, hpV⟩)
      ((affineSectionScalarMap (complexFibreMap C σ) (U ⊓ V)) a *
        A.e (U ⊓ V) inf_le_right (resL (complexLine C σ L) inf_le_left s)) =
      sectionEvaluation (complexFibreMap C σ)
        (complexRationalPointLift C σ (U ⊓ V) p ⟨hpU, hpV⟩)
        ((affineSectionScalarMap (complexFibreMap C σ) (U ⊓ V)) a) *
      sectionEvaluation (complexFibreMap C σ)
        (complexRationalPointLift C σ (U ⊓ V) p ⟨hpU, hpV⟩)
        (A.e (U ⊓ V) inf_le_right (resL (complexLine C σ L) inf_le_left s)) from
      map_mul ((U ⊓ V).topIso.inv ≫
        (complexRationalPointLift C σ (U ⊓ V) p ⟨hpU, hpV⟩).val.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom _ _]
  rw [sectionEvaluation_affineSectionScalarMap]

/-- Geometric complex constants act by actual endomorphisms of the algebraic
line sheaf, with its unchanged restriction maps. -/
def complexFibreAlgebraicLineSheafScalar (a : ℂ) :
    modAb (complexLine C σ L) ⟶ modAb (complexLine C σ L) := by
  refine ⟨{ app := ?_, naturality := ?_ }⟩
  · intro U
    exact AddCommGrpCat.ofHom
      { toFun := fun s => (affineSectionScalarMap (complexFibreMap C σ) U.unop) a • s
        map_zero' := smul_zero _
        map_add' := smul_add _ }
  · intro U V h
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    change Γ(complexLine C σ L, U.unop) at s
    change (affineSectionScalarMap (complexFibreMap C σ) V.unop) a •
        resL (complexLine C σ L) (leOfHom h.unop) s =
      resL (complexLine C σ L) (leOfHom h.unop)
        ((affineSectionScalarMap (complexFibreMap C σ) U.unop) a • s)
    rw [resL_smul]
    exact congrArg (fun b => b • resL (complexLine C σ L) (leOfHom h.unop) s)
      (congrArg (fun k => k.hom a)
        (affineSectionScalarMap_restrict (complexFibreMap C σ) (leOfHom h.unop))).symm

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

/-- On every open, algebraic geometric constants evaluate to the intrinsic
complex scalar action of holomorphic coefficients. -/
theorem complexFibreOpenAlgebraicLineEvaluation_scalar
    (U : (complexFibre C σ).Opens) (a : ℂ) (s : Γ(complexLine C σ L, U)) :
    complexFibreOpenAlgebraicLineEvaluation C σ hSmooth L U
        ((affineSectionScalarMap (complexFibreMap C σ) U) a • s) =
      a • complexFibreOpenAlgebraicLineEvaluation C σ hSmooth L U s := by
  apply Subtype.ext
  apply Subtype.ext
  funext i z
  change complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U
    ((affineSectionScalarMap (complexFibreMap C σ) U) a • s) i z.val =
      a * complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U s i z.val
  rw [complexFibreOpenAlgebraicLineCoefficient_apply C σ hSmooth L U
      ((affineSectionScalarMap (complexFibreMap C σ) U) a • s) i z.val z.property,
    complexFibreOpenAlgebraicLineCoefficient_apply C σ hSmooth L U s i z.val z.property]
  exact complexOpenLineSectionAt_scalar C σ L i.frame a s _ _ _

/-- The actual evaluation morphism intertwines the geometric algebraic scalar
endomorphism and the pushforward of the intrinsic holomorphic scalar. -/
theorem complexFibreAlgebraicLineSheafEvaluation_scalar (a : ℂ) :
    complexFibreAlgebraicLineSheafScalar C σ L a ≫
      complexFibreAlgebraicLineSheafEvaluation C σ hSmooth L =
    complexFibreAlgebraicLineSheafEvaluation C σ hSmooth L ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat (complexFibreAnalytificationMap C σ)).map
        (complexFibreModuleSheafScalarAdditive C σ
          (complexFibreHolomorphicLineSheaf C σ hSmooth L) a) := by
  apply CategoryTheory.Sheaf.Hom.ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  exact complexFibreOpenAlgebraicLineEvaluation_scalar C σ L hSmooth U.unop a s

end ArithCoh.Archimedean
