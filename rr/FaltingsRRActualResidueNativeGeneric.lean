import FaltingsRRActualResidueNativeJacobian

/-! SAME original generic-field inclusion of the actual native principal
order. Immediate consumer: SAME coefficient/J lattice versus localized
ORIGINAL finite-order trace dual,then determinant norm in intrinsic FRR. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
attribute [local instance] actualBasicSectionsCoordinateAlgebra actualResiduePrincipalOrderCommRing
  localTraceGenericField localTraceBaseFieldAlgebra localTraceBaseFieldTower
  localTraceGenericAlgebra localTraceGenericTower localTraceOriginalGenericTower
private theorem signedJacobian_ne_zero {F : Type} [Field F]
    (a c : ℕ) {p j u : F}
    (h : (-1 : F) ^ a * p = (-1 : F) ^ c * j * u)
    (hj : j ≠ 0) (hu : IsUnit u) : p ≠ 0 := by
  intro hp
  have hz : (-1 : F) ^ c * j * u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero c (neg_ne_zero.mpr one_ne_zero)) hj) hu.ne_zero
  rw [hp,mul_zero] at h
  exact hz h.symm

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]

/-- Original global coordinates have SAME native arithmetic and K-tensor
images; all scalar actions are the checked original ones. -/
theorem actualHorizontalLocalCoordinateMap_global (P : Ideal (𝓞 K)) [P.IsPrime]
    (b : Γ(E.D,⊤)) :
    actualHorizontalLocalCoordinateMap C.toProjectiveFlatRelativeCurve E P
      (Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := Localization.AtPrime P) b) =
      Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := K) b := by
  simp [actualHorizontalLocalCoordinateMap]

private theorem actualHorizontalLocalGlobal_ne_zero (P : Ideal (𝓞 K)) [P.IsPrime]
    (s : Γ(E.D,⊤)) (hs : s ≠ 0) :
    actualHorizontalLocalCoordinateMap C.toProjectiveFlatRelativeCurve E P
      (Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := Localization.AtPrime P) s) ≠ 0 := by
  rw [actualHorizontalLocalCoordinateMap_global]
  exact (map_ne_zero_iff _ (actualHorizontalCoordinateToGeneric_injective
    C.toProjectiveFlatRelativeCurve E)).mpr hs

/-- Canonical native principal-order inclusion into SAME original generic
field; denominator invertibility is produced from actual original s≠0. -/
def actualHorizontalNativePrincipalToGeneric (P : Ideal (𝓞 K)) [P.IsPrime]
    (s : Γ(E.D,⊤)) (hs : s ≠ 0) :=
  IsLocalization.liftAlgHom
    (S := Localization.Away (Algebra.TensorProduct.includeRight
      (R := 𝓞 K) (A := Localization.AtPrime P) s))
    (f := actualHorizontalLocalCoordinateMap C.toProjectiveFlatRelativeCurve E P)
    (M := Submonoid.powers (Algebra.TensorProduct.includeRight
      (R := 𝓞 K) (A := Localization.AtPrime P) s))
    (fun y => by
      obtain ⟨n,hn⟩ := y.property
      rw [←hn,map_pow]
      exact (isUnit_iff_ne_zero.mpr (actualHorizontalLocalGlobal_ne_zero C E P s hs)).pow n)

/-- Literal original localized-order coefficient formula. -/
def actualHorizontalNativePrincipalToGeneric_base (P : Ideal (𝓞 K)) [P.IsPrime]
    (s : Γ(E.D,⊤)) (hs : s ≠ 0)
    (b : Localization.AtPrime P ⊗[𝓞 K] Γ(E.D,⊤)) := by
  have h : actualHorizontalNativePrincipalToGeneric C E P s hs
      (algebraMap (Localization.AtPrime P ⊗[𝓞 K] Γ(E.D,⊤)) _ b) =
      actualHorizontalLocalCoordinateMap C.toProjectiveFlatRelativeCurve E P b := by
    unfold actualHorizontalNativePrincipalToGeneric
    exact IsLocalization.lift_eq _ b
  exact h

/-- Native localization loses no original element in the SAME generic field. -/
theorem actualHorizontalNativePrincipalToGeneric_injective (P : Ideal (𝓞 K)) [P.IsPrime]
    (s : Γ(E.D,⊤)) (hs : s ≠ 0) :
    Function.Injective (actualHorizontalNativePrincipalToGeneric C E P s hs) := by
  let η := actualHorizontalNativePrincipalToGeneric C E P s hs
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (Algebra.TensorProduct.includeRight
      (R := 𝓞 K) (A := Localization.AtPrime P) s)) η.toRingHom).mpr
  intro x y
  constructor
  · exact congrArg η
  · intro h
    have hf := (actualHorizontalNativePrincipalToGeneric_base C E P s hs x).symm.trans
      (h.trans (actualHorizontalNativePrincipalToGeneric_base C E P s hs y))
    exact congrArg (algebraMap (Localization.AtPrime P ⊗[𝓞 K] Γ(E.D,⊤)) _)
      (actualHorizontalLocalCoordinateMap_injective C.toProjectiveFlatRelativeCurve E P hf)


/-- The SAME original global coefficient remains its canonical K-tensor
coordinate after native principal localization. -/
def actualHorizontalNativePrincipalToGeneric_global (P : Ideal (𝓞 K)) [P.IsPrime]
    (s : Γ(E.D,⊤)) (hs : s ≠ 0) (b : Γ(E.D,⊤)) :=
  (actualHorizontalNativePrincipalToGeneric_base C E P s hs
    ((1 : Localization.AtPrime P) ⊗ₜ[𝓞 K] b)).trans
      (actualHorizontalLocalCoordinateMap_global C E P b)

private theorem originalChart_isLocalization (U : E.D.Opens) (s : Γ(E.D,⊤))
    (hU : U = E.D.basicOpen s) :
    letI : Algebra Γ(E.D,⊤) Γ(E.D,U) :=
      (E.D.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.toAlgebra
    IsLocalization.Away s Γ(E.D,U) := by
  subst U
  letI : Algebra Γ(E.D,⊤) Γ(E.D,E.D.basicOpen s) :=
    (E.D.presheaf.map (homOfLE (le_top : E.D.basicOpen s ≤ ⊤)).op).hom.toAlgebra
  exact (isAffineOpen_top E.D).isLocalization_basicOpen s

/-- Whole-map source-fidelity identity: native arithmetic localization and
transport of original chart sections commute with the SAME original
geometric generic-point map. Both sides are actual maps,not inputs. -/
def actualHorizontalNativeGeneric_scalarMap (P : Ideal (𝓞 K)) [P.IsPrime]
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).Opens)
    (s : Γ(E.D,⊤)) (hs : s ≠ 0)
    (hpre : (E.ι ≫ C.embedding) ⁻¹ᵁ V = E.D.basicOpen s)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V)] := by
  let U := (E.ι ≫ C.embedding) ⁻¹ᵁ V
  letI : Algebra Γ(E.D,⊤) Γ(E.D,U) :=
    (E.D.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.toAlgebra
  letI : IsLocalization.Away s Γ(E.D,U) := originalChart_isLocalization C E U s hpre
  let η := actualHorizontalNativePrincipalToGeneric C E P s hs
  let χ := actualHorizontalNativeResidueScalarMap C E P V s hpre
  have h : η.toRingHom.comp χ = actualHorizontalOpenToGeneric C E U := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    ext b
    change η (χ (E.D.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op b)) =
      actualHorizontalOpenToGeneric C E U
        (E.D.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op b)
    exact (congrArg η (actualHorizontalNativeResidueScalarMap_global C E P V s b hpre)).trans
      ((actualHorizontalNativePrincipalToGeneric_global C E P s hs b).trans
        (actualHorizontalOpenToGeneric_global_restriction C E U b).symm)
  exact h


/-- Nonvanishing of the EXACT actual native Tate polynomial Jacobian in
SAME original generic field,PRODUCED by original geometry and signedJ
normalization. No hJ/nondegeneracy/duality interface is supplied. -/
def actualHorizontalNativeTateJacobian_generic_ne_zero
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
  let V := (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g
  let Z : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens :=
    ⟨V,((ArithCoh.Projective.standardOpen_isAffine (𝓞 K) C.dimension k.2.1).basicOpen f).basicOpen g⟩
  let ha : Z.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1 :=
    ((ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen_le g).trans
      ((ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen_le f)
  let η := actualHorizontalNativePrincipalToGeneric C E P s hs
  let χ := actualHorizontalNativeResidueScalarMap C E P V s hpre
  let Q := actualHorizontalNativeLocalPrePresentation C E P k f g hV hj s hpre
  have H := actualHorizontalNativeLocalJacobian_residue C E P k f g hV hj s hpre
  have hSign := H.1.1
  rw [actualHorizontalNativeLocalPrePresentation_jacobian_eval C E P k f g hV hj s hpre] at hSign
  have hF := congrArg η hSign
  simp only [map_mul,map_pow,map_neg,map_one] at hF
  have hmap := DFunLike.congr_fun (actualHorizontalNativeGeneric_scalarMap C E P V s hs hpre)
    (actualHorizontalResidueJacobian C E k Z hV hj ha)
  change η (χ (actualHorizontalResidueJacobian C E k Z hV hj ha)) =
    actualHorizontalRationalResidueJacobian C E k Z hV hj ha at hmap
  rw [hmap] at hF
  have hNonzero := actualHorizontalRationalResidueJacobian_ne_zero C E Z k hV hj ha
  have hn := signedJacobian_ne_zero k.2.1.val C.codimension hF hNonzero (H.1.2.map η)
  rw [←actualHorizontalNativeLocalPrePresentation_jacobian_eval C E P k f g hV hj s hpre] at hn
  exact hn

end ArithCoh.Faltings.RiemannRochConstruction
