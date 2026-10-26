import RequestProject.Archimedean.ThetaFamily.OrderedInverseDeterminantPointNormalization
import RequestProject.FiniteHermitian.DeterminantLine

/-!
# The inverse determinant fibre of the original ordered quotient

UNCOMPILED SOURCE-ONLY CANDIDATE. Both this source and its PE dependencies
remain pending. The target is the algebraic dual of the actual degree-r
exterior power of Gamma of the original orderedQuotient point pullback.

All bases below are derived from the SAME sheaf rank frames used by the
original determinant cocycle. Independence is proved from their evaluated
matrix and the literal exterior determinant transformation. No arbitrary
identification of one-dimensional vector spaces is used.

This does not identify relative cohomology, specialize the supported
quotient on the curve, use beta invertibility, or assert any metric or theta
comparison. The constant pointLambda(E), including its inverse H1 factor,
has not been changed or canceled.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.OrderedFamily ArithCoh.FiniteHermitian

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (r : ℕ) (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)
  (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ r).left)

local notation "U" => orderedQuotientFrameOpen C σ hSmooth r E hE
local notation "A" => orderedQuotientRankFrame C σ hSmooth r E hE
local notation "Q" => orderedQuotient C σ r E
local notation "V" => orderedQuotientGeometricPointFibre C σ r E b
local notation "D" => orderedInverseDeterminantGeometricPointFibre C σ hSmooth r E hE b

/-- All original carrier charts containing the actual parameter point. -/
abbrev orderedQuotientPointChartIndex : Type :=
  {i : (orderedParameters C σ r).left // b (default : Spec (CommRingCat.of ℂ)) ∈ U i}

local notation "I" => orderedQuotientPointChartIndex C σ hSmooth r E hE b

/-- The already accepted chosen chart is an actual member of this family. -/
def orderedQuotientPointChartChosen : I :=
  ⟨b (default : Spec (CommRingCat.of ℂ)),
    mem_orderedQuotientFrameOpen C σ hSmooth r E hE
      (b (default : Spec (CommRingCat.of ℂ)))⟩

theorem orderedQuotientPointChart_range (i : I) :
    Set.range b ⊆ Set.range (U i.val).ι := by
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨b x, ?_⟩, rfl⟩
  simpa only [Subsingleton.elim x (default : Spec (CommRingCat.of ℂ))] using i.property

/-- The original scheme point is factored through each containing chart. -/
def orderedQuotientPointChartMap (i : I) :
    Spec (CommRingCat.of ℂ) ⟶ (U i.val).toScheme :=
  IsOpenImmersion.lift (U i.val).ι b
    (orderedQuotientPointChart_range C σ hSmooth r E hE b i)

theorem orderedQuotientPointChartMap_fac (i : I) :
    orderedQuotientPointChartMap C σ hSmooth r E hE b i ≫ (U i.val).ι = b := by
  dsimp [orderedQuotientPointChartMap]
  apply IsOpenImmersion.lift_fac

/-- There is no freedom in the point factorization through a fixed chart. -/
theorem orderedQuotientPointChartMap_unique (i : I)
    (bU : Spec (CommRingCat.of ℂ) ⟶ (U i.val).toScheme)
    (hbU : bU ≫ (U i.val).ι = b) :
    bU = orderedQuotientPointChartMap C σ hSmooth r E hE b i := by
  apply (cancel_mono (U i.val).ι).1
  rw [hbU, orderedQuotientPointChartMap_fac]

theorem orderedQuotientPointChartOverlap_range (i j : I) :
    Set.range b ⊆ Set.range (U i.val ⊓ U j.val).ι := by
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨b x, ?_⟩, rfl⟩
  constructor
  · simpa only [Subsingleton.elim x (default : Spec (CommRingCat.of ℂ))] using i.property
  · simpa only [Subsingleton.elim x (default : Spec (CommRingCat.of ℂ))] using j.property

/-- The original point also factors through the literal chart intersection. -/
def orderedQuotientPointChartOverlapMap (i j : I) :
    Spec (CommRingCat.of ℂ) ⟶ (U i.val ⊓ U j.val).toScheme :=
  IsOpenImmersion.lift (U i.val ⊓ U j.val).ι b
    (orderedQuotientPointChartOverlap_range C σ hSmooth r E hE b i j)

theorem orderedQuotientPointChartOverlapMap_fac (i j : I) :
    orderedQuotientPointChartOverlapMap C σ hSmooth r E hE b i j ≫
      (U i.val ⊓ U j.val).ι = b := by
  dsimp [orderedQuotientPointChartOverlapMap]
  apply IsOpenImmersion.lift_fac

/-- Literal evaluation on the literal overlap, including its topIso. -/
def orderedQuotientPointChartOverlapEvaluation (i j : I) :
    Γ((orderedParameters C σ r).left, U i.val ⊓ U j.val) →+* ℂ :=
  ((U i.val ⊓ U j.val).topIso.inv ≫
    (orderedQuotientPointChartOverlapMap C σ hSmooth r E hE b i j).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom

/-- The original quotient's actual rank-frame coordinates, without a new basis choice. -/
def orderedQuotientPointChartCoordinates (i : I) : V ≃ₗ[ℂ] (Fin r → ℂ) :=
  orderedQuotientPointCoordinates C σ r E b (U i.val)
    (orderedQuotientPointChartMap C σ hSmooth r E hE b i)
    (orderedQuotientPointChartMap_fac C σ hSmooth r E hE b i) (A i.val)

/-- The basis consists exactly of inverse images of the standard coordinate vectors. -/
def orderedQuotientPointChartBasis (i : I) : Module.Basis (Fin r) ℂ V :=
  Module.Basis.ofEquivFun (orderedQuotientPointChartCoordinates C σ hSmooth r E hE b i)

/-- The scalar chart on Gamma of the original inverse-determinant pullback. -/
def orderedInverseDeterminantPointChartCoordinates (i : I) : D ≃ₗ[ℂ] ℂ :=
  orderedInverseDeterminantPointCoordinates C σ hSmooth r E hE b i.val
    (orderedQuotientPointChartMap C σ hSmooth r E hE b i)
    (orderedQuotientPointChartMap_fac C σ hSmooth r E hE b i)

local notation "e" => orderedQuotientPointChartCoordinates C σ hSmooth r E hE b
local notation "β" => orderedQuotientPointChartBasis C σ hSmooth r E hE b
local notation "d" => orderedInverseDeterminantPointChartCoordinates C σ hSmooth r E hE b
local notation "ev" => orderedQuotientPointChartOverlapEvaluation C σ hSmooth r E hE b

/-- The original basis determinant is the determinant of the actual
j-to-i point-coordinate matrix, with no transposition or reversal inserted. -/
theorem orderedQuotientPointChartBasis_det_matrix (i j : I) :
    (β i).det (β j) =
      (geometricComplexRankPointFrameMatrix Q b (fun k : I => U k.val)
        (orderedQuotientPointChartMap C σ hSmooth r E hE b)
        (orderedQuotientPointChartMap_fac C σ hSmooth r E hE b)
        (fun k : I => rankFrameRestrictionIso (A k.val)) i j).det := by
  rw [Module.Basis.det_apply]
  apply congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M.det)
  ext a c
  rw [Module.Basis.toMatrix_apply]
  change (Module.Basis.ofEquivFun (e i)).repr
      ((Module.Basis.ofEquivFun (e j)) c) a = _
  rw [Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun]
  rfl

/-- The genuine exterior basis determinant equals evaluation of the same
original quotient transition that defines the cocycle carrier. -/
theorem orderedQuotientPointChartBasis_det_evaluation (i j : I) :
    (β i).det (β j) =
      ev i j (frameTransitionMatrix U A i.val j.val
        (U i.val ⊓ U j.val) inf_le_left inf_le_right).det := by
  rw [orderedQuotientPointChartBasis_det_matrix]
  rw [geometricComplexRankPointFrameMatrix_eq_evaluation Q b
    (fun k : I => U k.val) (fun k : I => A k.val)
    (orderedQuotientPointChartMap C σ hSmooth r E hE b)
    (orderedQuotientPointChartMap_fac C σ hSmooth r E hE b)
    i j (U i.val ⊓ U j.val) inf_le_left inf_le_right
    (orderedQuotientPointChartOverlapMap C σ hSmooth r E hE b i j)
    (orderedQuotientPointChartOverlapMap_fac C σ hSmooth r E hE b i j)]
  exact (RingHom.map_det (ev i j) _).symm

/-- A version with the reversed matrix on the SAME i,j overlap. -/
theorem orderedQuotientPointChartBasis_det_reversed_evaluation (i j : I) :
    (β j).det (β i) =
      ev i j (frameTransitionMatrix U A j.val i.val
        (U i.val ⊓ U j.val) inf_le_right inf_le_left).det := by
  rw [orderedQuotientPointChartBasis_det_matrix]
  rw [geometricComplexRankPointFrameMatrix_eq_evaluation Q b
    (fun k : I => U k.val) (fun k : I => A k.val)
    (orderedQuotientPointChartMap C σ hSmooth r E hE b)
    (orderedQuotientPointChartMap_fac C σ hSmooth r E hE b)
    j i (U i.val ⊓ U j.val) inf_le_right inf_le_left
    (orderedQuotientPointChartOverlapMap C σ hSmooth r E hE b i j)
    (orderedQuotientPointChartOverlapMap_fac C σ hSmooth r E hE b i j)]
  exact (RingHom.map_det (ev i j) _).symm

/-- Evaluate a genuine dual exterior vector on the top wedge of the actual
quotient chart basis. The inverse is proved by exterior dual reconstruction. -/
def orderedQuotientPointDualExteriorCoordinate (i : I) :
    Module.Dual ℂ (⋀[ℂ]^r V) ≃ₗ[ℂ] ℂ := by
  refine LinearEquiv.ofLinear
    (Module.Dual.eval ℂ (⋀[ℂ]^r V) (detVector (β i)))
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (detCoordinate (β i)).toLinearMap) ?_ ?_
  · apply LinearMap.ext
    intro z
    change (z • (detCoordinate (β i)).toLinearMap) (detVector (β i)) = z
    simp only [LinearMap.smul_apply, LinearEquiv.coe_coe,
      detCoordinate_detVector, smul_eq_mul, mul_one]
  · apply LinearMap.ext
    intro φ
    change φ (detVector (β i)) • (detCoordinate (β i)).toLinearMap = φ
    exact detDual_reconstruct (β i) φ

@[simp]
theorem orderedQuotientPointDualExteriorCoordinate_apply (i : I)
    (φ : Module.Dual ℂ (⋀[ℂ]^r V)) :
    orderedQuotientPointDualExteriorCoordinate C σ hSmooth r E hE b i φ =
      φ (detVector (β i)) := rfl

@[simp]
theorem orderedQuotientPointDualExteriorCoordinate_symm_apply (i : I) (z : ℂ) :
    (orderedQuotientPointDualExteriorCoordinate C σ hSmooth r E hE b i).symm z =
      z • (detCoordinate (β i)).toLinearMap := rfl

/-- The dual top-exterior coordinate changes by the reversed determinant.
This is derived from the actual exterior-vector transformation. -/
theorem orderedQuotientPointDualExteriorCoordinate_transition (i j : I)
    (φ : Module.Dual ℂ (⋀[ℂ]^r V)) :
    orderedQuotientPointDualExteriorCoordinate C σ hSmooth r E hE b i φ =
      ev i j (frameTransitionMatrix U A j.val i.val
        (U i.val ⊓ U j.val) inf_le_right inf_le_left).det *
      orderedQuotientPointDualExteriorCoordinate C σ hSmooth r E hE b j φ := by
  rw [orderedQuotientPointDualExteriorCoordinate_apply,
    orderedQuotientPointDualExteriorCoordinate_apply,
    detVector_change (β j) (β i), map_smul, smul_eq_mul,
    orderedQuotientPointChartBasis_det_reversed_evaluation]

/-- The actual inverse-determinant point chart has precisely the same law. -/
theorem orderedInverseDeterminantPointChartCoordinates_transition (i j : I) (v : D) :
    d i v =
      ev i j (frameTransitionMatrix U A j.val i.val
        (U i.val ⊓ U j.val) inf_le_right inf_le_left).det * d j v :=
  orderedInverseDeterminantPointCoordinates_transition C σ hSmooth r E hE b
    i.val j.val
    (orderedQuotientPointChartMap C σ hSmooth r E hE b i)
    (orderedQuotientPointChartMap_fac C σ hSmooth r E hE b i)
    (orderedQuotientPointChartMap C σ hSmooth r E hE b j)
    (orderedQuotientPointChartMap_fac C σ hSmooth r E hE b j)
    (U i.val ⊓ U j.val) inf_le_left inf_le_right
    (orderedQuotientPointChartOverlapMap C σ hSmooth r E hE b i j)
    (orderedQuotientPointChartOverlapMap_fac C σ hSmooth r E hE b i j) v

/-- The local map is defined only from the actual paired quotient and cocycle charts. -/
def orderedInverseDeterminantPointEquivOnChart (i : I) :
    D ≃ₗ[ℂ] Module.Dual ℂ (⋀[ℂ]^r V) :=
  (d i).trans (orderedQuotientPointDualExteriorCoordinate C σ hSmooth r E hE b i).symm

/-- The actual local comparison is independent of every carrier chart containing b. -/
theorem orderedInverseDeterminantPointEquivOnChart_independent (i j : I) :
    orderedInverseDeterminantPointEquivOnChart C σ hSmooth r E hE b i =
      orderedInverseDeterminantPointEquivOnChart C σ hSmooth r E hE b j := by
  apply LinearEquiv.ext
  intro v
  apply (orderedQuotientPointDualExteriorCoordinate C σ hSmooth r E hE b i).injective
  change orderedQuotientPointDualExteriorCoordinate C σ hSmooth r E hE b i
      ((orderedQuotientPointDualExteriorCoordinate C σ hSmooth r E hE b i).symm (d i v)) =
    orderedQuotientPointDualExteriorCoordinate C σ hSmooth r E hE b i
      ((orderedQuotientPointDualExteriorCoordinate C σ hSmooth r E hE b j).symm (d j v))
  rw [LinearEquiv.apply_symm_apply,
    orderedQuotientPointDualExteriorCoordinate_transition,
    LinearEquiv.apply_symm_apply,
    orderedInverseDeterminantPointChartCoordinates_transition]

/-- The normalized identification of the actual inverse-determinant fibre
with the dual determinant of the ORIGINAL quotient fibre. -/
def orderedInverseDeterminantPointEquiv :
    D ≃ₗ[ℂ] Module.Dual ℂ (⋀[ℂ]^r V) :=
  orderedInverseDeterminantPointEquivOnChart C σ hSmooth r E hE b
    (orderedQuotientPointChartChosen C σ hSmooth r E hE b)

/-- The global definition agrees with the map from every original containing chart. -/
theorem orderedInverseDeterminantPointEquiv_eq_chart (i : I) :
    orderedInverseDeterminantPointEquiv C σ hSmooth r E hE b =
      orderedInverseDeterminantPointEquivOnChart C σ hSmooth r E hE b i :=
  orderedInverseDeterminantPointEquivOnChart_independent C σ hSmooth r E hE b _ i

/-- Normalization on the actual top wedge, independent of the defining chart. -/
theorem orderedInverseDeterminantPointEquiv_apply_detVector (i : I) (v : D) :
    orderedInverseDeterminantPointEquiv C σ hSmooth r E hE b v (detVector (β i)) =
      d i v := by
  rw [orderedInverseDeterminantPointEquiv_eq_chart C σ hSmooth r E hE b i]
  change ((orderedQuotientPointDualExteriorCoordinate C σ hSmooth r E hE b i).symm
    (d i v)) (detVector (β i)) = _
  exact (orderedQuotientPointDualExteriorCoordinate C σ hSmooth r E hE b i).apply_symm_apply _

/-- On every decomposable exterior vector the map is the actual determinant
functional of the quotient chart, with the actual inverse-cocycle coordinate. -/
theorem orderedInverseDeterminantPointEquiv_apply_wedge
    (i : I) (v : D) (w : Fin r → V) :
    orderedInverseDeterminantPointEquiv C σ hSmooth r E hE b v
        (exteriorPower.ιMulti ℂ r w) = d i v * (β i).det w := by
  rw [orderedInverseDeterminantPointEquiv_eq_chart C σ hSmooth r E hE b i]
  change ((orderedQuotientPointDualExteriorCoordinate C σ hSmooth r E hE b i).symm
    (d i v)) (exteriorPower.ιMulti ℂ r w) = _
  rw [orderedQuotientPointDualExteriorCoordinate_symm_apply,
    LinearMap.smul_apply, LinearEquiv.coe_coe, detCoordinate_apply_wedge, smul_eq_mul]

/-- The empty-rank overlap scalar is one, so the construction includes r=0. -/
theorem orderedInverseDeterminantPoint_rank_zero_transition
    (b₀ : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ 0).left)
    (i j : orderedQuotientPointChartIndex C σ hSmooth 0 E hE b₀) :
    orderedQuotientPointChartOverlapEvaluation C σ hSmooth 0 E hE b₀ i j
      (frameTransitionMatrix
        (orderedQuotientFrameOpen C σ hSmooth 0 E hE)
        (orderedQuotientRankFrame C σ hSmooth 0 E hE) j.val i.val
        (orderedQuotientFrameOpen C σ hSmooth 0 E hE i.val ⊓
          orderedQuotientFrameOpen C σ hSmooth 0 E hE j.val)
        inf_le_right inf_le_left).det = 1 := by
  rw [Matrix.det_fin_zero, map_one]

end ArithCoh.Archimedean.ThetaFamily
