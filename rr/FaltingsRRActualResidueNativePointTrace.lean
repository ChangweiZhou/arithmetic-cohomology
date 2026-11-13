import FaltingsRRActualResidueNativePointEvaluation

/-! Actual original supported-unit point values and native trace determinant.
Immediate FRR receiver: literal finite trace/norm versus original point residues.
No supplied pairing/evaluation/frame or metric compatibility. -/
noncomputable section
open scoped TensorProduct nonZeroDivisors
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor
open ArithCoh.SerreLambda ArithCoh.SheafCoh ArithCoh.Archimedean ArithCoh.DRR
namespace ArithCoh.Faltings.RiemannRochConstruction
attribute [local instance] actualBasicSectionsCoordinateAlgebra RestrictScalars.moduleOrig localTraceCoordinateFinite
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance nativePointTraceGenericField :
    Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

/-- Literal original supported-unit H0 enters SAME coordinate ring by the
canonical pullbackUnitIso and actual H0/sections map. -/
def actualHorizontalSupportedUnitH0ToGeneric :
    actualHorizontalSupportedUnitH0Carrier C E →ₗ[𝓞 K]
      primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E :=
  (Algebra.TensorProduct.includeRight : Γ(E.D,⊤) →ₐ[𝓞 K]
    primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E).toLinearMap.comp
    ((actualHorizontalUnitH0SectionsEquiv C E).toLinearMap.comp
      (actualHorizontalSupportedUnitH0 C E).toLinearMap)

variable (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ)
/-- ACTUAL original scheme point evaluates the SAME canonical unit H0 section. -/
def actualHorizontalSupportedUnitH0PointValue
    (w : actualHorizontalSupportedUnitH0Carrier C E) : ℂ := by
  letI : Nonempty (⊤ : E.D.Opens) := ⟨⟨genericPoint E.D,trivial⟩⟩
  exact actualHorizontalResidueOpenPointEvaluation C E σ i ⊤
    (actualHorizontalUnitH0SectionsEquiv C E (actualHorizontalSupportedUnitH0 C E w))

/-- Actual point value is SAME native generic coefficient evaluation. -/
theorem actualHorizontalSupportedUnitH0PointValue_eq_embedding
    (w : actualHorizontalSupportedUnitH0Carrier C E) :
    letI : Algebra K ℂ := σ.toAlgebra
    actualHorizontalSupportedUnitH0PointValue C E σ i w =
      actualHorizontalResidueSupportEmbedding C E σ i
        (actualHorizontalSupportedUnitH0ToGeneric C E w) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Nonempty (⊤ : E.D.Opens) := ⟨⟨genericPoint E.D,trivial⟩⟩
  unfold actualHorizontalSupportedUnitH0PointValue
  rw [actualHorizontalResidueOpenPointEvaluation_eq_embedding,actualHorizontalOpenToGeneric_top]
  rfl

/-- Actual supported-unit geometric point evaluation is arithmetic linear. -/
def actualHorizontalSupportedUnitH0PointLinear :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)).toAlgebra
    actualHorizontalSupportedUnitH0Carrier C E →ₗ[𝓞 K] ℂ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq' rfl
  exact (((actualHorizontalResidueSupportEmbedding C E σ i).toLinearMap.restrictScalars (𝓞 K)).comp
    (actualHorizontalSupportedUnitH0ToGeneric C E)).copy
      (actualHorizontalSupportedUnitH0PointValue C E σ i)
      (funext (actualHorizontalSupportedUnitH0PointValue_eq_embedding C E σ i))

/-- Canonical universal extension of ACTUAL supported-unit point evaluation. -/
def actualHorizontalSupportedUnitH0PointGenericLinear :
    letI : Algebra K ℂ := σ.toAlgebra
    (K ⊗[𝓞 K] actualHorizontalSupportedUnitH0Carrier C E) →ₗ[K] ℂ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq' rfl
  exact (actualHorizontalSupportedUnitH0PointLinear C E σ i).liftBaseChange K

/-- WHOLE original supported-unit generic point evaluation square. -/
theorem actualHorizontalSupportedUnitH0PointGenericLinear_eq :
    letI : Algebra K ℂ := σ.toAlgebra
    actualHorizontalSupportedUnitH0PointGenericLinear C E σ i =
      (actualHorizontalResidueSupportEmbedding C E σ i).toLinearMap.comp
        (actualHorizontalSupportedUnitH0GenericEquiv C E).toLinearMap := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq' rfl
  ext w
  change (1 : K) • actualHorizontalSupportedUnitH0PointValue C E σ i w =
    actualHorizontalResidueSupportEmbedding C E σ i
      (actualHorizontalSupportedUnitH0GenericEquiv C E (1 ⊗ₜ[𝓞 K] w))
  rw [one_smul,actualHorizontalSupportedUnitH0GenericEquiv_tmul,
    actualHorizontalSupportedUnitH0PointValue_eq_embedding]
  rfl

variable (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]

/-- The SAME original native trace determinant factors into ACTUAL unit and
residue point-evaluation determinants on ALL produced support components.
The native bases,component order and their relation are PRODUCED. -/
def actualHorizontalSupportedResidueTraceScalar_actual_point_factorization := by
  letI : Algebra K ℂ := σ.toAlgebra
  let b := (actualHorizontalSupportedUnitH0DetData C E).basis
  let r := b.map (actualHorizontalSupportedUnitH0GenericEquiv C E)
  let bw := (actualHorizontalResidueH0DetData C E).basis
  let sw := bw.map (actualHorizontalResidueH0GenericEquiv C E k V hV hj ha)
  let idx := sw.indexEquiv r
  let s := sw.reindex idx
  let f := actualHorizontalResidueSupportEmbedding C E σ
  let F := Equiv.ofBijective f (actualHorizontalResidueSupportEmbedding_bijective C E σ)
  have result : ∃ e : Fin (actualHorizontalSupportedUnitH0DetData C E).rank ≃
      actualHorizontalResidueSupportIndex C E σ,
      σ (actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha) =
        Matrix.det (fun a j => actualHorizontalSupportedUnitH0PointGenericLinear C E σ (e a) (b j)) *
        Matrix.det (fun a j => actualHorizontalResidueH0PointGenericLinear C E k V hV hj ha σ (e a)
          (bw (idx.symm j))) := by
    obtain ⟨eτ,hτ⟩ := actualHorizontalTraceScalar_embedding_factorization C E r s σ
    let e := eτ.trans F.symm
    refine ⟨e,?_⟩
    have he (a : Fin (actualHorizontalSupportedUnitH0DetData C E).rank) : f (e a) = eτ a := by
      change F (F.symm (eτ a)) = eτ a
      exact F.apply_symm_apply _
    have hpoint : σ (actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha) =
        Matrix.det (fun a j => f (e a) (r j)) * Matrix.det (fun a j => f (e a) (s j)) := by
      simp_rw [he]
      exact hτ
    rw [hpoint]
    congr 1
    · congr 1
      funext a j
      rw [actualHorizontalSupportedUnitH0PointGenericLinear_eq]
      rfl
    · congr 1
      funext a j
      rw [actualHorizontalResidueH0PointGenericLinear_eq]
      simp only [s,sw,Module.Basis.reindex_apply,Module.Basis.map_apply]
      rfl
  exact result

end ArithCoh.Faltings.RiemannRochConstruction
