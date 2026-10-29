import FaltingsRRActualResidueGeometricTraceDual

/-! SAME original geometric residue-J trace-dual lattice on actual arithmetic
horizontal charts. Immediate consumer: actual residue H0 localization/descent
and its finite determinant norm in intrinsic arithmetic-surface Faltings–RR. -/
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem coefficientQuotient_span {S R L α : Type}
    [CommRing S] [CommRing R] [Field L] [Algebra S L]
    (χ : R →+* S) (c : α → R) (hc : ∃ a, c a = 1) (J : L) :
    Submodule.span S (Set.range (fun a => algebraMap S L (χ (c a)) / J)) =
      Submodule.span S {J⁻¹} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change algebraMap S L (χ (c a)) / J ∈ Submodule.span S {J⁻¹}
    rw [div_eq_mul_inv]
    simpa only [Algebra.smul_def] using
      (Submodule.smul_mem (Submodule.span S {J⁻¹}) (χ (c a))
        (Submodule.subset_span (Set.mem_singleton _)))
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    obtain ⟨a,ha⟩ := hc
    have h := Submodule.subset_span (R := S)
      (Set.mem_range_self (f := fun a => algebraMap S L (χ (c a)) / J) a)
    simpa only [ha,map_one,one_div] using h

open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
attribute [local instance] actualBasicSectionsCoordinateAlgebra actualResiduePrincipalOrderCommRing
  localTraceCoordinateFinite localTraceGenericField localTraceBaseFieldAlgebra localTraceBaseFieldTower
  localTraceGenericAlgebra localTraceGenericTower localTraceOriginalGenericTower
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

private theorem actualLocalResidue_formula
    (k : actualResidueFrameIndex C)
    (Z : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ Z.1 ≤ actualResidueFrameOpen C E k)
    (hj : Z.1 ≤ C.regularImmersion.U k.1)
    (ha : Z.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ Z.1)]
    (hU : (E.ι ≫ C.embedding) ⁻¹ᵁ Z.1 ≤ E.ι ⁻¹ᵁ actualResidueFrameOpen C E k)
    (w : Γ(actualHorizontalResidueRestriction C E,(E.ι ≫ C.embedding) ⁻¹ᵁ Z.1)) :
    actualHorizontalLocalJacobianResidue C E k Z hV hj ha w =
      actualHorizontalOpenToGeneric C E ((E.ι ≫ C.embedding) ⁻¹ᵁ Z.1)
        ((actualHorizontalResidueRestrictionCoordinates C E k).e _ hU w) /
          actualHorizontalRationalResidueJacobian C E k Z hV hj ha := by
  unfold actualHorizontalLocalJacobianResidue actualHorizontalResidueGenericCoefficientOn
  congr 1

omit [IsIntegral E.D] in
private theorem actualFrameCoordinate_surjective
    (k : actualResidueFrameIndex C) (U : E.D.Opens)
    (hU : U ≤ E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) :
    ∃ w, (actualHorizontalResidueRestrictionCoordinates C E k).e U hU w = 1 :=
  ((actualHorizontalResidueRestrictionCoordinates C E k).e U hU).surjective 1

/-- The literal original LOCAL residue-line sections, with their SAME
coefficient/J formula, span exactly the localized ORIGINAL trace dual.
Global H0 restriction/localization and chart descent remain separate. -/
def actualHorizontalLocalResidue_span_traceDual
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP : P ≠ ⊥) (k : actualResidueFrameIndex C)
    (f : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
      ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1))
    (g : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
      (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen f))
    (hV : C.embedding ⁻¹ᵁ (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g ≤
      actualResidueFrameOpen C E k)
    (hj : (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g ≤ C.regularImmersion.U k.1)
    (s : Γ(E.D,⊤)) (hs : s ≠ 0)
    (hpre : (E.ι ≫ C.embedding) ⁻¹ᵁ
      (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g = E.D.basicOpen s)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g)] := by
  let A := Localization.AtPrime P
  let S := Localization.Away (Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := A) s)
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let η := actualHorizontalNativePrincipalToGeneric C E P s hs
  letI : Algebra S L := η.toRingHom.toAlgebra
  letI : IsScalarTower A S L := IsScalarTower.of_algebraMap_eq (fun a => (η.commutes a).symm)
  let V := (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g
  let Z : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens :=
    ⟨V,((ArithCoh.Projective.standardOpen_isAffine (𝓞 K) C.dimension k.2.1).basicOpen f).basicOpen g⟩
  let ha : Z.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1 :=
    ((ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen_le g).trans
      ((ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen_le f)
  let U := (E.ι ≫ C.embedding) ⁻¹ᵁ V
  let hU : U ≤ E.ι ⁻¹ᵁ actualResidueFrameOpen C E k := fun z hz => hV hz
  let c : Γ(actualHorizontalResidueRestriction C E,U) ≃ₗ[Γ(E.D,U)] Γ(E.D,U) :=
    (actualHorizontalResidueRestrictionCoordinates C E k).e U hU
  let χ := actualHorizontalNativeResidueScalarMap C E P V s hpre
  let J := actualHorizontalRationalResidueJacobian C E k Z hV hj ha
  have hfun : actualHorizontalLocalJacobianResidue C E k Z hV hj ha =
      fun w => algebraMap S L (χ (c w)) / J := by
    funext w
    rw [actualLocalResidue_formula C E k Z hV hj ha hU w]
    have h := DFunLike.congr_fun (actualHorizontalNativeGeneric_scalarMap C E P V s hs hpre) (c w)
    rw [←h]
    rfl
  have hc : ∃ w, c w = (1 : Γ(E.D,U)) := actualFrameCoordinate_surjective C E k U hU
  have hspan := coefficientQuotient_span χ (fun w => c w) hc J
  rw [←hfun] at hspan
  exact hspan.trans (actualHorizontalGeometricPrincipal_traceDual C E P hP k f g hV hj s hs hpre).symm

end ArithCoh.Faltings.RiemannRochConstruction
