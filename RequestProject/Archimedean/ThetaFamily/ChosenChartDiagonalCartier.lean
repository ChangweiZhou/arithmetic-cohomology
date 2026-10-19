import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalEquation
import RequestProject.Archimedean.PrincipalAffinePointEquiv
import RequestProject.Archimedean.SectionCartierEquationInChart
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The actual diagonal Cartier equation in the chosen affine tensor chart

Both copies of the section ring carry the scalar action induced by the
original complex-fibre structure map. The tensor projection is its actual
base change, and its diagonal is Spec of multiplication. The relative
smooth section theorem constructs a principal neighborhood and a regular
generator of the literal diagonal kernel. The actual coordinate difference
is then a multiple of this generator.

This source does not assert joint analytic invertibility of that multiplier.
That follows in the receiving analytic principal-chart proof from the
coordinate difference derivative and one product-neighborhood shrink.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "A" => SectionRing C σ hSmooth p

local instance chosenSectionAlgebra : Algebra ℂ A :=
  affineSectionAlgebra (complexFibreMap C σ) (d).affineOpen

abbrev TensorRing := A ⊗[ℂ] A
abbrev affineScheme : Scheme := Spec (CommRingCat.of A)
abbrev tensorScheme : Scheme := Spec (CommRingCat.of (TensorRing C σ hSmooth p))

/-- The scalar map is the one on the actual chosen-chart section ring. -/
def affineStructure : affineScheme C σ hSmooth p ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ A))

/-- The actual complex structure of the affine tensor product. -/
def tensorStructure : tensorScheme C σ hSmooth p ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (TensorRing C σ hSmooth p)))

/-- Second projection from the literal affine product. -/
def tensorProjection : tensorScheme C σ hSmooth p ⟶ affineScheme C σ hSmooth p :=
  Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : A →ₐ[ℂ] A ⊗[ℂ] A).toRingHom)

/-- The actual affine diagonal, with no ideal or generator supplied. -/
def tensorDiagonal : affineScheme C σ hSmooth p ⟶ tensorScheme C σ hSmooth p :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lmul' ℂ (S := A)).toRingHom)

theorem tensorProjection_eq :
    tensorProjection C σ hSmooth p =
      (pullbackSpecIso ℂ A A).inv ≫
        pullback.snd (affineStructure C σ hSmooth p) (affineStructure C σ hSmooth p) :=
  (pullbackSpecIso_inv_snd ℂ A A).symm

theorem tensorDiagonal_eq :
    tensorDiagonal C σ hSmooth p =
      pullback.diagonal (affineStructure C σ hSmooth p) ≫
        (pullbackSpecIso ℂ A A).hom := by
  change Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lmul' ℂ (S := A)).toRingHom) =
    pullback.diagonal (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) ≫
      (pullbackSpecIso ℂ A A).hom
  rw [diagonal_SpecMap]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[simp] theorem tensorDiagonal_projection :
    tensorDiagonal C σ hSmooth p ≫ tensorProjection C σ hSmooth p =
      𝟙 (affineScheme C σ hSmooth p) := by
  rw [tensorDiagonal_eq, tensorProjection_eq]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, pullback.diagonal_snd]

theorem tensorProjection_structure :
    tensorProjection C σ hSmooth p ≫ affineStructure C σ hSmooth p =
      tensorStructure C σ hSmooth p := by
  dsimp only [tensorProjection, affineStructure, tensorStructure]
  rw [← Spec.map_comp]
  congr 1
  ext c
  exact (Algebra.TensorProduct.includeRight : A →ₐ[ℂ] A ⊗[ℂ] A).commutes c

theorem tensorDiagonal_structure :
    tensorDiagonal C σ hSmooth p ≫ tensorStructure C σ hSmooth p =
      affineStructure C σ hSmooth p := by
  rw [← tensorProjection_structure, ← Category.assoc, tensorDiagonal_projection,
    Category.id_comp]

/-- The original curve smoothness induces the same dimension on the affine chart. -/
theorem affineStructure_smoothOne :
    SmoothOfRelativeDimension 1 (affineStructure C σ hSmooth p) := by
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  change SmoothOfRelativeDimension 1
    (Spec.map (affineSectionScalarMap (complexFibreMap C σ) (d).affineOpen))
  rw [spec_affineSectionScalarMap (complexFibreMap C σ) (d).affineOpen (d).isAffineOpen]
  exact inferInstanceAs
    (SmoothOfRelativeDimension (0 + 1) ((d).isAffineOpen.fromSpec ≫ complexFibreMap C σ))

/-- Relative dimension one follows from the actual tensor-product base change. -/
theorem tensorProjection_smoothOne :
    SmoothOfRelativeDimension 1 (tensorProjection C σ hSmooth p) := by
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  rw [tensorProjection_eq]
  apply (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1)
    (pullbackSpecIso ℂ A A).inv _).2
  exact MorphismProperty.pullback_snd _ _ (affineStructure_smoothOne C σ hSmooth p)

/-- The actual underlying affine point of the chart center. -/
def affineCenter : affineScheme C σ hSmooth p :=
  Spec.map (CommRingCat.ofHom (evaluation C σ hSmooth p 0).toRingHom) default

/-- Canonical global section of the tensor spectrum corresponding to a tensor. -/
def tensorGlobalSection (x : TensorRing C σ hSmooth p) :
    Γ(tensorScheme C σ hSmooth p, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (TensorRing C σ hSmooth p))).inv x

/-- The coordinate difference is in the actual diagonal ideal of global sections. -/
theorem tensorGlobalSection_diagonalEquation_mem :
    tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p) ∈
      (tensorDiagonal C σ hSmooth p).ker.ideal
        ⟨⊤, isAffineOpen_top (tensorScheme C σ hSmooth p)⟩ := by
  letI : QuasiCompact (tensorDiagonal C σ hSmooth p) := by
    dsimp only [tensorDiagonal]
    infer_instance
  rw [Scheme.Hom.ker_apply]
  change (tensorDiagonal C σ hSmooth p).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of (TensorRing C σ hSmooth p))).inv.hom
      (diagonalEquation C σ hSmooth p)) = 0
  have hn := congrArg (fun f => f.hom (diagonalEquation C σ hSmooth p))
    (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (Algebra.TensorProduct.lmul' ℂ (S := A)).toRingHom))
  have hz : Algebra.TensorProduct.lmul' ℂ (S := A)
      (diagonalEquation C σ hSmooth p) = 0 :=
    diagonalEquation_mem_kernel C σ hSmooth p
  change (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
      (Algebra.TensorProduct.lmul' ℂ (S := A) (diagonalEquation C σ hSmooth p)) =
    (tensorDiagonal C σ hSmooth p).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (TensorRing C σ hSmooth p))).inv.hom
        (diagonalEquation C σ hSmooth p)) at hn
  rw [← hn, hz, map_zero]

/-- A principal neighborhood of the actual diagonal center, its genuine
regular Cartier generator, and the coefficient of the original coordinate
difference in that generator. Every equation is constructed from the curve. -/
theorem tensorDiagonal_exists_cartierEquation :
    ∃ a : Γ(tensorScheme C σ hSmooth p, ⊤),
      tensorDiagonal C σ hSmooth p (affineCenter C σ hSmooth p) ∈
        (tensorScheme C σ hSmooth p).basicOpen a ∧
      ∃ t : Γ(tensorScheme C σ hSmooth p,
          (tensorScheme C σ hSmooth p).basicOpen a),
        t ∈ nonZeroDivisors Γ(tensorScheme C σ hSmooth p,
          (tensorScheme C σ hSmooth p).basicOpen a) ∧
        (tensorDiagonal C σ hSmooth p).ker.ideal
          ((tensorScheme C σ hSmooth p).affineBasicOpen
            (U := ⟨⊤, isAffineOpen_top (tensorScheme C σ hSmooth p)⟩) a) = Ideal.span {t} ∧
        ∃ v : Γ(tensorScheme C σ hSmooth p,
            (tensorScheme C σ hSmooth p).basicOpen a),
          affineSectionRestriction ((tensorScheme C σ hSmooth p).basicOpen_le a)
            (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p)) =
              v * t := by
  letI : IsSeparated (tensorProjection C σ hSmooth p) := by
    dsimp only [tensorProjection]
    infer_instance
  letI : SmoothOfRelativeDimension 1 (tensorProjection C σ hSmooth p) :=
    tensorProjection_smoothOne C σ hSmooth p
  let V : (tensorScheme C σ hSmooth p).affineOpens :=
    ⟨⊤, isAffineOpen_top (tensorScheme C σ hSmooth p)⟩
  obtain ⟨a, ha, t, ht, hI⟩ := section_cartier_equation_in_affine_chart
    (tensorProjection C σ hSmooth p) (tensorDiagonal C σ hSmooth p)
    (tensorDiagonal_projection C σ hSmooth p) (affineCenter C σ hSmooth p)
    V (by trivial)
  have hm : affineSectionRestriction ((tensorScheme C σ hSmooth p).basicOpen_le a)
      (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p)) ∈
        (tensorDiagonal C σ hSmooth p).ker.ideal
          ((tensorScheme C σ hSmooth p).affineBasicOpen
            (U := ⟨⊤, isAffineOpen_top (tensorScheme C σ hSmooth p)⟩) a) := by
    rw [← (tensorDiagonal C σ hSmooth p).ker.map_ideal_basicOpen V a]
    exact Ideal.mem_map_of_mem _ (tensorGlobalSection_diagonalEquation_mem C σ hSmooth p)
  rw [hI] at hm
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hm
  exact ⟨a, ha, t, ht, hI, v, hv.symm⟩

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
