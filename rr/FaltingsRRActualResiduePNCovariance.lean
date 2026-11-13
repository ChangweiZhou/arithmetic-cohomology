import FaltingsRRActualResidueCartierCovariance

/-! Exact PN coordinate independence of the SAME original residue map.
Consumed by original finite residue H0/trace-dual lattice descent and the
minimal finite norm in intrinsic arithmetic-surface Faltings–Riemann–Roch. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Geom
namespace ArithCoh.Faltings.RiemannRochConstruction
private theorem sameFrameTransition {X : Scheme.{0}} {F : X.Modules}
    {T U V W : X.Opens} (A : ModuleTrivialOn F T)
    (hU : U ≤ T) (hV : V ≤ T) (hu : W ≤ U) (hv : W ≤ V) :
    lineTransition (A.mono hU) (A.mono hV) W hu hv = 1 := by
  change A.e W (hu.trans hU) ((A.e W (hv.trans hV)).symm 1) = 1
  exact LinearEquiv.apply_symm_apply _ _

attribute [local irreducible] lineCoordinatesOfRestrictionIso

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- Every actual E-pullback coefficient has EXACT same original PN scalar
as its original signed Jacobian. -/
theorem actualHorizontalResidueRestrictionCoordinates_PN
    (j : C.regularImmersion.ι) (a b : Fin (C.dimension + 1)) (x : C.X)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).Opens)
    (ha : C.embedding ⁻¹ᵁ V ≤ actualResidueFrameOpen C E (j,a,x))
    (hb : C.embedding ⁻¹ᵁ V ≤ actualResidueFrameOpen C E (j,b,x))
    (hVa : V ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension a)
    (hVb : V ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension b)
    (s : Γ(actualHorizontalResidueRestriction C E,(E.ι ≫ C.embedding) ⁻¹ᵁ V)) :
    (actualHorizontalResidueRestrictionCoordinates C E (j,a,x)).e
      ((E.ι ≫ C.embedding) ⁻¹ᵁ V) (E.ι.preimage_mono ha) s =
    (E.ι ≫ C.embedding).app V (resO (le_inf hVa hVb)
      ((ArithCoh.Projective.coordinatePowerCocycle (𝓞 K) C.dimension
        (-((C.dimension : ℤ)+1))).transition a b)) *
    (actualHorizontalResidueRestrictionCoordinates C E (j,b,x)).e
      ((E.ι ≫ C.embedding) ⁻¹ᵁ V) (E.ι.preimage_mono hb) s := by
  have hn : lineTransition (actualResidueNormalCoordinates C E (j,a,x))
      (actualResidueNormalCoordinates C E (j,b,x)) (C.embedding ⁻¹ᵁ V) ha hb = 1 := by
    unfold actualResidueNormalCoordinates
    apply sameFrameTransition
  have hi : lineTransition (actualResidueInverseCoordinates C E (j,a,x))
      (actualResidueInverseCoordinates C E (j,b,x)) (C.embedding ⁻¹ᵁ V) ha hb = 1 := by
    rw [actualResidueInverseCoordinates_transition]
    unfold lineTransition
    exact LinearEquiv.apply_symm_apply _ _
  have h := FrameTransport.actualHorizontalResidueRestriction_coordinates_transition C E
    (j,a,x) (j,b,x) (C.embedding ⁻¹ᵁ V) ha hb s
  rw [hn,hi,one_mul,mul_one,
    FrameTransport.actualResidueAmbientCoordinates_PN C E (j,a,x) (j,b,x) V ha hb hVa hVb] at h
  exact h

variable [IsIntegral E.D]
local instance : Algebra (𝓞 K) Γ(E.D,⊤) := coordinateAlgebra C.toProjectiveFlatRelativeCurve E
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

/-- The actual geometric residue quotient is independent of the original
projective coordinate chart; its common multiplier and nonvanishing are proved. -/
theorem actualHorizontalLocalJacobianResidue_PN
    (j : C.regularImmersion.ι) (a b : Fin (C.dimension + 1)) (x : C.X)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (ha : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (j,a,x))
    (hb : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (j,b,x))
    (hj : V.1 ≤ C.regularImmersion.U j)
    (hVa : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension a)
    (hVb : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension b)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
    (s : Γ(actualHorizontalResidueRestriction C E,(E.ι ≫ C.embedding) ⁻¹ᵁ V.1)) :
    actualHorizontalLocalJacobianResidue C E (j,a,x) V ha hj hVa s =
      actualHorizontalLocalJacobianResidue C E (j,b,x) V hb hj hVb s := by
  let U := (E.ι ≫ C.embedding) ⁻¹ᵁ V.1
  let u : Γ(E.D,U) := (E.ι ≫ C.embedding).app V.1 (resO (le_inf hVa hVb)
    ((ArithCoh.Projective.coordinatePowerCocycle (𝓞 K) C.dimension
      (-((C.dimension : ℤ)+1))).transition a b))
  let φ := actualHorizontalOpenToGeneric C E U
  have hc : actualHorizontalResidueGenericCoefficientOn C E (j,a,x) U (E.ι.preimage_mono ha) s =
      φ u * actualHorizontalResidueGenericCoefficientOn C E (j,b,x) U (E.ι.preimage_mono hb) s := by
    unfold actualHorizontalResidueGenericCoefficientOn
    change φ _ = φ u * φ _
    rw [← map_mul]
    congr 1
    exact actualHorizontalResidueRestrictionCoordinates_PN C E j a b x V.1 ha hb hVa hVb s
  have hJ : actualHorizontalRationalResidueJacobian C E (j,a,x) V ha hj hVa =
      φ u * actualHorizontalRationalResidueJacobian C E (j,b,x) V hb hj hVb := by
    unfold actualHorizontalRationalResidueJacobian
    change φ _ = φ u * φ _
    rw [← map_mul]
    congr 1
    simpa only [Nat.cast_add,Nat.cast_one] using
      actualHorizontalResidueJacobian_PN C E j a b x V ha hb hj hVa hVb
  unfold actualHorizontalLocalJacobianResidue
  apply (div_eq_div_iff
    (actualHorizontalRationalResidueJacobian_ne_zero C E V (j,a,x) ha hj hVa)
    (actualHorizontalRationalResidueJacobian_ne_zero C E V (j,b,x) hb hj hVb)).mpr
  rw [hc,hJ]
  ring

end ArithCoh.Faltings.RiemannRochConstruction
