import FaltingsRRActualResidueNativeTraceProduct
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! SAME actual finite trace determinant under an original complex embedding.
Immediate consumer: compare native c-prime with actual support residue
pairing via the original generic-coordinate evaluations. This does not
assert a metric,derived Serre trace,or a point-frame isometry. -/
noncomputable section
open scoped TensorProduct Matrix
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor
open ArithCoh.DRR ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RiemannRochConstruction
attribute [local instance] actualBasicSectionsCoordinateAlgebra localTraceCoordinateFinite
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance traceEmbeddingGenericField :
    Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

/-- The actual trace determinant's entries in any two reference bases. -/
theorem actualHorizontalTraceScalar_matrix
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (r s : Module.Basis ι K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E)) :
    determinantScalar s r.dualBasis
      ((Algebra.traceForm K _).toDual (traceForm_nondegenerate K _)) =
        Matrix.det (fun i j => Algebra.trace K _ (s j * r i)) := by
  unfold determinantScalar
  rw [Module.Basis.det_apply]
  congr 1
  ext i j
  rw [Module.Basis.toMatrix_apply,Module.Basis.dualBasis_repr]
  rfl

/-- Base extension uses the sum of evaluations of SAME original generic
coordinates,with no independently supplied complex pairing matrix. -/
theorem actualHorizontalTraceScalar_embedding
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (r s : Module.Basis ι K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E))
    (σ : K →+* ℂ) :
    letI : Algebra K ℂ := σ.toAlgebra
    σ (determinantScalar s r.dualBasis
      ((Algebra.traceForm K _).toDual (traceForm_nondegenerate K _))) =
        Matrix.det (fun i j => ∑ τ :
          (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) →ₐ[K] ℂ,
          τ (s j) * τ (r i)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  rw [actualHorizontalTraceScalar_matrix C E,RingHom.map_det]
  congr 1
  ext i j
  change algebraMap K ℂ (Algebra.trace K _ (s j * r i)) = _
  rw [trace_eq_sum_embeddings ℂ]
  simp only [map_mul]

/-- A complete embedding order is PRODUCED from the actual reference-basis
rank. The trace determinant factors into the two SAME evaluation determinants,
with unit rows followed by residue columns and no extra sign. -/
def actualHorizontalTraceScalar_embedding_factorization
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (r s : Module.Basis ι K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E))
    (σ : K →+* ℂ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  have result : ∃ e : ι ≃ (L →ₐ[K] ℂ),
      σ (determinantScalar s r.dualBasis
        ((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L))) =
        Matrix.det (fun a i => e a (r i)) * Matrix.det (fun a j => e a (s j)) := by
    let e : ι ≃ (L →ₐ[K] ℂ) := Fintype.equivOfCardEq
      ((Module.finrank_eq_card_basis r).symm.trans (AlgHom.card K L ℂ).symm)
    refine ⟨e,?_⟩
    rw [actualHorizontalTraceScalar_embedding C E r s σ]
    let BR : Matrix ι ι ℂ := fun a i => e a (r i)
    let BS : Matrix ι ι ℂ := fun a j => e a (s j)
    have hM : (fun i j => ∑ τ : L →ₐ[K] ℂ,τ (s j) * τ (r i)) = BRᵀ * BS := by
      ext i j
      change (∑ τ : L →ₐ[K] ℂ,τ (s j) * τ (r i)) =
        ∑ a : ι,e a (r i) * e a (s j)
      calc
        _ = ∑ a : ι,e a (s j) * e a (r i) :=
          (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          exact mul_comm _ _
    rw [hM,Matrix.det_mul,Matrix.det_transpose]
  exact result

variable (k : actualResidueFrameIndex C)
    (V : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]

/-- Matrix is defined from the SAME native unit/residue H0 generic bases and
actual generic embeddings;no trace-compatibility field is an input. -/
def actualHorizontalNativeResidueEmbeddingMatrix (σ : K →+* ℂ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  let r := (actualHorizontalUnitH0DetData C E).basis.map
    (actualHorizontalUnitH0GenericEquiv C E)
  let sw := (actualHorizontalResidueH0DetData C E).basis.map
    (actualHorizontalResidueH0GenericEquiv C E k V hV hj ha)
  let s := sw.reindex (sw.indexEquiv r)
  exact fun i j => ∑ τ :
    (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) →ₐ[K] ℂ,
    τ (s j) * τ (r i)

/-- The ORIGINAL native finite scalar has this literal complex determinant. -/
theorem actualHorizontalNativeResidueTraceScalar_embedding (σ : K →+* ℂ) :
    σ (actualHorizontalNativeResidueTraceScalar C E k V hV hj ha) =
      Matrix.det (actualHorizontalNativeResidueEmbeddingMatrix C E k V hV hj ha σ) := by
  unfold actualHorizontalNativeResidueTraceScalar actualHorizontalNativeResidueEmbeddingMatrix
  exact actualHorizontalTraceScalar_embedding C E _ _ σ

/-- The original native finite scalar has the product of literal unit/residue
embedding determinants,with complete evaluation index and rank produced. -/
def actualHorizontalNativeResidueTraceScalar_embedding_factorization (σ : K →+* ℂ) := by
  let r := (actualHorizontalUnitH0DetData C E).basis.map
    (actualHorizontalUnitH0GenericEquiv C E)
  let sw := (actualHorizontalResidueH0DetData C E).basis.map
    (actualHorizontalResidueH0GenericEquiv C E k V hV hj ha)
  let s := sw.reindex (sw.indexEquiv r)
  exact actualHorizontalTraceScalar_embedding_factorization C E r s σ

end ArithCoh.Faltings.RiemannRochConstruction
