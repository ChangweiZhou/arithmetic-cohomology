import FaltingsRRActualConormalEquationTransport

/-! The TRUE original conormal equation matrix computes BOTH original normal
frame and signed Jacobian scalars. Consumed by residue quotient overlap and
actual finite trace-dual descent in intrinsic arithmetic-surface Faltings–RR. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Geom
open ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates
namespace ArithCoh.Faltings.RiemannRochConstruction
private theorem normalSameFrameTransition {X : Scheme.{0}} {F : X.Modules}
    {T U V W : X.Opens} (A : ModuleTrivialOn F T)
    (hU : U ≤ T) (hV : V ≤ T) (hu : W ≤ U) (hv : W ≤ V) :
    lineTransition (A.mono hU) (A.mono hV) W hu hv = 1 := by
  change A.e W (hu.trans hU) ((A.e W (hv.trans hV)).symm 1) = 1
  exact LinearEquiv.apply_symm_apply _ _

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- The original equation determinant multiplies the SAME ambient Jacobian
modulo the actual embedding ideal, with the quotient-first wedge convention. -/
private theorem actualAmbientJacobian_equation_matrix (j k : C.regularImmersion.ι)
    (a : Fin (C.dimension + 1))
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hj : V.1 ≤ C.regularImmersion.U j) (hk : V.1 ≤ C.regularImmersion.U k)
    (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension a)
    (A : Matrix (Fin C.codimension) (Fin C.codimension) Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V.1))
    (hA : ∀ b, residueAtlasEquationFamilyOn C j hj b =
      ∑ d, A b d * residueAtlasEquationFamilyOn C k hk d) (r : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V.1)) :
    C.embedding.app V.1 (ambientJacobian C j a hj ha r) =
      C.embedding.app V.1 A.det * C.embedding.app V.1 (ambientJacobian C k a hk ha r) := by
  letI := ambientAlgebra C V.1
  have h := jacobianDerivation_matrix C.codimension_add_one
    (KaehlerDifferential.D (𝓞 K) Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V.1))
    (residueAtlasEquationFamilyOn C j hj) (ambientVol C a ha)
    (residueAtlasEquationFamilyOn C k hk) A hA r
  rw [residueAtlasEquationFamilyOn_ideal C k V.2 hk] at h
  have he : C.embedding.app V.1 (ambientJacobian C j a hj ha r -
      A.det * ambientJacobian C k a hk ha r) = 0 := h
  rwa [map_sub,sub_eq_zero,map_mul] at he

/-- The SAME Cartier generator is unchanged by original normal-chart change. -/
theorem actualResidueCartierEquation_Normal (j k : C.regularImmersion.ι)
    (a : Fin (C.dimension + 1)) (x : C.X) (W : C.X.Opens)
    (hj : W ≤ actualResidueFrameOpen C E (j,a,x))
    (hk : W ≤ actualResidueFrameOpen C E (k,a,x)) :
    actualResidueCartierEquation C E (j,a,x) W hj =
      actualResidueCartierEquation C E (k,a,x) W hk := by
  unfold actualResidueCartierEquation actualResidueCartierNativeBasis
  rfl

/-- The SAME geometric signed Jacobian transforms by the TRUE original
normal determinant cocycle, computed by a PRODUCED equation matrix. -/
theorem actualHorizontalResidueJacobian_Normal (j k : C.regularImmersion.ι)
    (a : Fin (C.dimension + 1)) (x : C.X)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hVj : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (j,a,x))
    (hVk : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (k,a,x))
    (hj : V.1 ≤ C.regularImmersion.U j) (hk : V.1 ≤ C.regularImmersion.U k)
    (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension a) :
    actualHorizontalResidueJacobian C E (j,a,x) V hVj hj ha =
      (show Γ(E.D,(E.ι ≫ C.embedding) ⁻¹ᵁ V.1) from
        E.ι.app (C.embedding ⁻¹ᵁ V.1)
          (resO (le_inf (C.embedding.preimage_mono hj) (C.embedding.preimage_mono hk))
            ((normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)).transition j k))) *
      actualHorizontalResidueJacobian C E (k,a,x) V hVk hk ha := by
  obtain ⟨A,hA,hdet⟩ := actualConormalEquationMatrix_exists C j k V hj hk
  let tJ := actualResidueAmbientEquation C E (j,a,x) V hVj
  let tK := actualResidueAmbientEquation C E (k,a,x) V hVk
  have ht : C.embedding.app V.1 tJ = C.embedding.app V.1 tK :=
    (actualResidueAmbientEquation_lifts C E (j,a,x) V hVj).trans
      ((actualResidueCartierEquation_Normal C E j k a x _ hVj hVk).trans
        (actualResidueAmbientEquation_lifts C E (k,a,x) V hVk).symm)
  have hJ := actualResidueJacobian_lift_independent C (j,a,x) V hj ha tJ tK ht
  have he := actualAmbientJacobian_equation_matrix C j k a V hj hk ha A hA tK
  unfold actualHorizontalResidueJacobian
  simp only [Scheme.Hom.comp_app,CommRingCat.hom_comp,RingHom.coe_comp,Function.comp_apply]
  change E.ι.app (C.embedding ⁻¹ᵁ V.1) (C.embedding.app V.1 (ambientJacobian C j a hj ha tJ)) = _
  rw [hJ,he,← hdet,map_mul]
  rfl

attribute [local irreducible] lineCoordinatesOfRestrictionIso

/-- EVERY actual residue coefficient has the SAME TRUE normal cocycle
as its original signed Jacobian. -/
theorem actualHorizontalResidueRestrictionCoordinates_Normal
    (j k : C.regularImmersion.ι) (a : Fin (C.dimension + 1)) (x : C.X)
    (W : C.X.Opens) (hj : W ≤ actualResidueFrameOpen C E (j,a,x))
    (hk : W ≤ actualResidueFrameOpen C E (k,a,x))
    (s : Γ(actualHorizontalResidueRestriction C E,E.ι ⁻¹ᵁ W)) :
    (actualHorizontalResidueRestrictionCoordinates C E (j,a,x)).e
      (E.ι ⁻¹ᵁ W) (E.ι.preimage_mono hj) s =
    E.ι.app W (resO (le_inf (hj.trans (inf_le_left.trans inf_le_left))
      (hk.trans (inf_le_left.trans inf_le_left)))
      ((normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)).transition j k)) *
    (actualHorizontalResidueRestrictionCoordinates C E (k,a,x)).e
      (E.ι ⁻¹ᵁ W) (E.ι.preimage_mono hk) s := by
  have ha : lineTransition (actualResidueAmbientCoordinates C E (j,a,x))
      (actualResidueAmbientCoordinates C E (k,a,x)) W hj hk = 1 := by
    unfold actualResidueAmbientCoordinates
    apply normalSameFrameTransition
  have hi : lineTransition (actualResidueInverseCoordinates C E (j,a,x))
      (actualResidueInverseCoordinates C E (k,a,x)) W hj hk = 1 := by
    rw [actualResidueInverseCoordinates_transition]
    unfold lineTransition
    exact LinearEquiv.apply_symm_apply _ _
  have h := FrameTransport.actualHorizontalResidueRestriction_coordinates_transition C E
    (j,a,x) (k,a,x) W hj hk s
  rw [ha,hi,mul_one,mul_one,FrameTransport.actualResidueNormalCoordinates_transition] at h
  exact h

variable [IsIntegral E.D]
local instance : Algebra (𝓞 K) Γ(E.D,⊤) := coordinateAlgebra C.toProjectiveFlatRelativeCurve E
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

/-- The actual coefficient/J residue is independent of the original normal
chart. Equation matrices,frame scalars and nonvanishing are all produced. -/
theorem actualHorizontalLocalJacobianResidue_Normal
    (j k : C.regularImmersion.ι) (a : Fin (C.dimension + 1)) (x : C.X)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hVj : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (j,a,x))
    (hVk : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (k,a,x))
    (hj : V.1 ≤ C.regularImmersion.U j) (hk : V.1 ≤ C.regularImmersion.U k)
    (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension a)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
    (s : Γ(actualHorizontalResidueRestriction C E,(E.ι ≫ C.embedding) ⁻¹ᵁ V.1)) :
    actualHorizontalLocalJacobianResidue C E (j,a,x) V hVj hj ha s =
      actualHorizontalLocalJacobianResidue C E (k,a,x) V hVk hk ha s := by
  let U := (E.ι ≫ C.embedding) ⁻¹ᵁ V.1
  let u : Γ(E.D,U) := E.ι.app (C.embedding ⁻¹ᵁ V.1)
    (resO (le_inf (C.embedding.preimage_mono hj) (C.embedding.preimage_mono hk))
      ((normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)).transition j k))
  let φ := actualHorizontalOpenToGeneric C E U
  have hc : actualHorizontalResidueGenericCoefficientOn C E (j,a,x) U (E.ι.preimage_mono hVj) s =
      φ u * actualHorizontalResidueGenericCoefficientOn C E (k,a,x) U (E.ι.preimage_mono hVk) s := by
    unfold actualHorizontalResidueGenericCoefficientOn
    change φ _ = φ u * φ _
    rw [← map_mul]
    congr 1
    exact actualHorizontalResidueRestrictionCoordinates_Normal C E j k a x _ hVj hVk s
  have hJ : actualHorizontalRationalResidueJacobian C E (j,a,x) V hVj hj ha =
      φ u * actualHorizontalRationalResidueJacobian C E (k,a,x) V hVk hk ha := by
    unfold actualHorizontalRationalResidueJacobian
    change φ _ = φ u * φ _
    rw [← map_mul]
    congr 1
    exact actualHorizontalResidueJacobian_Normal C E j k a x V hVj hVk hj hk ha
  unfold actualHorizontalLocalJacobianResidue
  apply (div_eq_div_iff
    (actualHorizontalRationalResidueJacobian_ne_zero C E V (j,a,x) hVj hj ha)
    (actualHorizontalRationalResidueJacobian_ne_zero C E V (k,a,x) hVk hk ha)).mpr
  rw [hc,hJ]
  ring

/-- On the SAME actual affine overlap, the original coefficient/J residue
is independent of ALL original normal,PN and Cartier chart choices. -/
theorem actualHorizontalLocalJacobianResidue_chart
    (i l : actualResidueFrameIndex C)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hi : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E i)
    (hl : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E l)
    (hji : V.1 ≤ C.regularImmersion.U i.1) (hjl : V.1 ≤ C.regularImmersion.U l.1)
    (hai : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i.2.1)
    (hal : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension l.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
    (s : Γ(actualHorizontalResidueRestriction C E,(E.ι ≫ C.embedding) ⁻¹ᵁ V.1)) :
    actualHorizontalLocalJacobianResidue C E i V hi hji hai s =
      actualHorizontalLocalJacobianResidue C E l V hl hjl hal s := by
  rcases i with ⟨j,a,x⟩
  rcases l with ⟨k,b,y⟩
  have hm : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (j,a,y) := by
    intro z hz
    exact ⟨(hi hz).1,(hl hz).2⟩
  have hn : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (j,b,y) := by
    intro z hz
    exact ⟨⟨(hi hz).1.1,(hl hz).1.2⟩,(hl hz).2⟩
  calc
    _ = actualHorizontalLocalJacobianResidue C E (j,a,y) V hm hji hai s :=
      (actualHorizontalLocalJacobianResidue_Cartier C E j a x y V hi hm hji hai s).symm
    _ = actualHorizontalLocalJacobianResidue C E (j,b,y) V hn hji hal s :=
      actualHorizontalLocalJacobianResidue_PN C E j a b y V hm hn hji hai hal s
    _ = _ := actualHorizontalLocalJacobianResidue_Normal C E j k b y V hn hl hji hjl hal s

end ArithCoh.Faltings.RiemannRochConstruction
