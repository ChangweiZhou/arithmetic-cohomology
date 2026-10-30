import FaltingsRRActualResidueGlobalExtension

/-! SAME original geometric residue-J trace-dual lattice on actual arithmetic
horizontal charts. Immediate consumer: actual residue H0 localization/descent
and its finite determinant norm in intrinsic arithmetic-surface Faltings–RR. -/
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem unitGenerator_mem_span {S L α : Type} [CommRing S]
    [AddCommGroup L] [Module S L] (f : α → L) (a : α) (u : Sˣ) (z : L)
    (h : f a = (u:S) • z) : z ∈ Submodule.span S (Set.range f) := by
  have hm := Submodule.smul_mem (Submodule.span S (Set.range f))
    ((u⁻¹:Sˣ):S) (Submodule.subset_span (Set.mem_range_self a))
  rw [h,smul_smul,←Units.val_mul,inv_mul_cancel,Units.val_one,one_smul] at hm
  exact hm

private theorem powerQuotient_unitSmul {R S L : Type}
    [CommRing R] [CommRing S] [Field L] [Algebra S L]
    (f : R →+* S) (s : R) (u : Sˣ) (hf : f s = (u:S)) (n : ℕ) (J : L) :
    algebraMap S L (f (s ^ n)) / J = ((u ^ n : Sˣ):S) • J⁻¹ := by
  rw [map_pow,hf]
  simp only [Algebra.smul_def,Units.val_pow_eq_pow_val,div_eq_mul_inv]

open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
attribute [local instance] actualBasicSectionsCoordinateAlgebra actualResiduePrincipalOrderCommRing
  localTraceCoordinateFinite localTraceGenericField localTraceBaseFieldAlgebra localTraceBaseFieldTower
  localTraceGenericAlgebra localTraceGenericTower localTraceOriginalGenericTower
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

private theorem actualGlobalResidue_formula
    (k : actualResidueFrameIndex C)
    (Z : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ Z.1 ≤ actualResidueFrameOpen C E k)
    (hj : Z.1 ≤ C.regularImmersion.U k.1)
    (ha : Z.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ Z.1)]
    (hU : (E.ι ≫ C.embedding) ⁻¹ᵁ Z.1 ≤ E.ι ⁻¹ᵁ actualResidueFrameOpen C E k)
    (w : Γ(actualHorizontalResidueRestriction C E,⊤)) :
    actualHorizontalGlobalJacobianResidue C E k Z hV hj ha w =
      actualHorizontalOpenToGeneric C E ((E.ι ≫ C.embedding) ⁻¹ᵁ Z.1)
        ((actualHorizontalResidueRestrictionCoordinates C E k).e _ hU ((actualHorizontalResidueRestriction C E).presheaf.map (homOfLE le_top).op w)) /
          actualHorizontalRationalResidueJacobian C E k Z hV hj ha := by
  unfold actualHorizontalGlobalJacobianResidue actualHorizontalLocalJacobianResidue actualHorizontalResidueGenericCoefficientOn
  congr 1

attribute [local instance] RestrictScalars.moduleOrig

/-- Literal native H0 image and literal global residue-section image have
EXACTLY the same elements, through the checked ORIGINAL H0 equivalence. -/
theorem actualHorizontalResidueH0Image_coe_eq_global
    (k : actualResidueFrameIndex C)
    (Z : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ Z.1 ≤ actualResidueFrameOpen C E k)
    (hj : Z.1 ≤ C.regularImmersion.U k.1)
    (ha : Z.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ Z.1)] :
    (actualHorizontalResidueH0Image C E k Z hV hj ha : Set
      (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E)) =
        Set.range (actualHorizontalGlobalJacobianResidue C E k Z hV hj ha) := by
  let e : actualHorizontalResidueH0 C E ≃ Γ(actualHorizontalResidueRestriction C E,⊤) :=
    (actualHorizontalResidueH0SectionsEquiv C E).toEquiv.trans
      (rsLinearEquiv (𝓞 K) Γ(E.D,⊤) Γ(actualHorizontalResidueRestriction C E,⊤)).toEquiv
  change Set.range ((actualHorizontalGlobalJacobianResidue C E k Z hV hj ha) ∘ e) = _
  exact e.surjective.range_comp _

/-- Actual GLOBAL residue-line sections span the ORIGINAL trace dual after
SAME native chart localization. Exact chart covariance/global descent remain
separate; no global duality or isometry is asserted. -/
private def actualGlobalResidue_unitCertificate
    (P : Ideal (𝓞 K)) [P.IsPrime] (k : actualResidueFrameIndex C)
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
  let N := A ⊗[𝓞 K] Γ(E.D,⊤)
  let sN : N := Algebra.TensorProduct.includeRight s
  let S := Localization.Away sN
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let B := actualHorizontalLocalTraceOrder C.toProjectiveFlatRelativeCurve E P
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
  let J := actualHorizontalRationalResidueJacobian C E k Z hV hj ha
  let φ := actualHorizontalGlobalJacobianResidue C E k Z hV hj ha
  have result : ∃ (u : Sˣ) (w : Γ(actualHorizontalResidueRestriction C E,⊤)),
      φ w = (u:S) • J⁻¹ := by
    obtain ⟨n,w,hc⟩ := actualHorizontalResidue_globalFramePowerOn C E k U s hpre hU
    obtain ⟨u,hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := S) sN
    have hφ : φ w = ((u ^ n : Sˣ) : S) • J⁻¹ := by
      dsimp only [φ]
      rw [actualGlobalResidue_formula C E k Z hV hj ha hU w,hc]
      dsimp only [ArithCoh.Geom.resO]
      rw [actualHorizontalOpenToGeneric_global_restriction]
      have hmap := actualHorizontalNativePrincipalToGeneric_global C E P s hs (s ^ n)
      rw [←hmap]
      change η (algebraMap N S (Algebra.TensorProduct.includeRight (s ^ n))) / J = _
      let ψ : Γ(E.D,⊤) →+* S := (algebraMap N S).comp
        (Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := A)).toRingHom
      have hψ : ψ s = (u:S) := hu.symm
      exact powerQuotient_unitSmul ψ s u hψ n J
    exact ⟨u ^ n,w,hφ⟩
  exact result

def actualHorizontalGlobalResidue_span_traceDual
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
  let N := A ⊗[𝓞 K] Γ(E.D,⊤)
  let sN : N := Algebra.TensorProduct.includeRight s
  let S := Localization.Away sN
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let B := actualHorizontalLocalTraceOrder C.toProjectiveFlatRelativeCurve E P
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
  let J := actualHorizontalRationalResidueJacobian C E k Z hV hj ha
  let φ := actualHorizontalGlobalJacobianResidue C E k Z hV hj ha
  have result : Submodule.span S (Set.range φ) =
      Submodule.span S (Submodule.traceDual A K (1 : Submodule B L) : Set L) := by
    have hlo := actualHorizontalLocalResidue_span_traceDual C E P hP k f g hV hj s hs hpre
    have hgeo := actualHorizontalGeometricPrincipal_traceDual C E P hP k f g hV hj s hs hpre
    have hle : Submodule.span S (Set.range φ) ≤ Submodule.span S {J⁻¹} := by
      rw [←hgeo,←hlo]
      apply Submodule.span_le.mpr
      rintro _ ⟨w,rfl⟩
      exact Submodule.subset_span ⟨(actualHorizontalResidueRestriction C E).presheaf.map
        (homOfLE (le_top : U ≤ ⊤)).op w,rfl⟩
    obtain ⟨u,w,hφ⟩ := actualGlobalResidue_unitCertificate C E P k f g hV hj s hs hpre
    have hone : J⁻¹ ∈ Submodule.span S (Set.range φ) :=
      unitGenerator_mem_span (S := S) (L := L) φ w u J⁻¹ hφ
    rw [hgeo]
    exact le_antisymm hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hone)
  exact result

/-- SAME literal native residue H0 image localizes to the ORIGINAL finite
order trace dual on each genuine original chart. No global chart-covariance
or descent or metric identity is supplied or asserted. -/
def actualHorizontalResidueH0Image_local_traceDual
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
  let B := actualHorizontalLocalTraceOrder C.toProjectiveFlatRelativeCurve E P
  let η := actualHorizontalNativePrincipalToGeneric C E P s hs
  letI : Algebra S L := η.toRingHom.toAlgebra
  letI : IsScalarTower A S L := IsScalarTower.of_algebraMap_eq (fun a => (η.commutes a).symm)
  let V := (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g
  let Z : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens :=
    ⟨V,((ArithCoh.Projective.standardOpen_isAffine (𝓞 K) C.dimension k.2.1).basicOpen f).basicOpen g⟩
  let ha : Z.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1 :=
    ((ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen_le g).trans
      ((ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen_le f)
  have result : Submodule.span S (actualHorizontalResidueH0Image C E k Z hV hj ha : Set L) =
      Submodule.span S (Submodule.traceDual A K (1 : Submodule B L) : Set L) := by
    rw [actualHorizontalResidueH0Image_coe_eq_global]
    exact actualHorizontalGlobalResidue_span_traceDual C E P hP k f g hV hj s hs hpre
  exact result

end ArithCoh.Faltings.RiemannRochConstruction
