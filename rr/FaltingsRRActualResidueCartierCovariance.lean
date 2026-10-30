import FaltingsRRActualResidueFrameTransport

/-! Exact Cartier equation independence of the SAME geometric residue map.
Consumed by global original residue H0/trace-dual lattice descent, its minimal
finite norm, and the intrinsic arithmetic-surface Faltings–Riemann–Roch theorem. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Geom
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- Actual E-pullback coordinates acquire precisely the SAME original
Cartier multiplier as the signed Jacobian. -/
theorem actualHorizontalResidueRestrictionCoordinates_Cartier
    (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1)) (x y : C.X)
    (W : C.X.Opens) (hx : W ≤ actualResidueFrameOpen C E (j,a,x))
    (hy : W ≤ actualResidueFrameOpen C E (j,a,y))
    (s : Γ(actualHorizontalResidueRestriction C E,E.ι ⁻¹ᵁ W)) :
    (actualHorizontalResidueRestrictionCoordinates C E (j,a,y)).e
      (E.ι ⁻¹ᵁ W) (E.ι.preimage_mono hy) s =
    E.ι.app W (actualResidueCartierTransition C E x y W
      (hx.trans inf_le_right) (hy.trans inf_le_right)) *
    (actualHorizontalResidueRestrictionCoordinates C E (j,a,x)).e
      (E.ι ⁻¹ᵁ W) (E.ι.preimage_mono hx) s := by
  rw [lineTransition_apply (actualHorizontalResidueRestrictionCoordinates C E (j,a,y))
    (actualHorizontalResidueRestrictionCoordinates C E (j,a,x))
    (E.ι ⁻¹ᵁ W) (E.ι.preimage_mono hy) (E.ι.preimage_mono hx) s,
    FrameTransport.actualHorizontalResidueRestriction_transition C E (j,a,y) (j,a,x) W hy hx]
  have h := actualHorizontalResidueCoordinates_Cartier C E j a x y W hx hy
    (((actualHorizontalResidueCoordinates C E (j,a,x)).e W hx).symm 1)
  rw [LinearEquiv.apply_symm_apply,mul_one] at h
  change lineTransition (actualHorizontalResidueCoordinates C E (j,a,y))
    (actualHorizontalResidueCoordinates C E (j,a,x)) W hy hx = _ at h
  rw [h]

private theorem quotient_of_same_multiplier {F : Type} [Field F]
    {c d J L u : F} (hc : c = u*d) (hJ : J = u*L)
    (hJ0 : J ≠ 0) (hL0 : L ≠ 0) : c/J = d/L := by
  apply (div_eq_div_iff hJ0 hL0).mpr
  rw [hc,hJ]
  ring

attribute [local irreducible] lineCoordinatesOfRestrictionIso

variable [IsIntegral E.D]

local instance : Algebra (𝓞 K) Γ(E.D,⊤) := coordinateAlgebra C.toProjectiveFlatRelativeCurve E
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

/-- Changing the actual Cartier equation leaves the SAME coefficient/J
residue unchanged. Both Jacobian nonvanishing proofs are geometric outputs. -/
theorem actualHorizontalLocalJacobianResidue_Cartier
    (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1)) (x y : C.X)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hx : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (j,a,x))
    (hy : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (j,a,y))
    (hj : V.1 ≤ C.regularImmersion.U j)
    (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension a)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
    (s : Γ(actualHorizontalResidueRestriction C E,(E.ι ≫ C.embedding) ⁻¹ᵁ V.1)) :
    actualHorizontalLocalJacobianResidue C E (j,a,y) V hy hj ha s =
      actualHorizontalLocalJacobianResidue C E (j,a,x) V hx hj ha s := by
  let U := (E.ι ≫ C.embedding) ⁻¹ᵁ V.1
  let u : Γ(E.D,U) := E.ι.app (C.embedding ⁻¹ᵁ V.1)
    (actualResidueCartierTransition C E x y _ (hx.trans inf_le_right) (hy.trans inf_le_right))
  let φ := actualHorizontalOpenToGeneric C E U
  unfold actualHorizontalLocalJacobianResidue
  apply quotient_of_same_multiplier (u := φ u)
  · unfold actualHorizontalResidueGenericCoefficientOn
    change φ _ = φ u * φ _
    rw [← map_mul]
    congr 1
    exact actualHorizontalResidueRestrictionCoordinates_Cartier C E j a x y _ hx hy s
  · unfold actualHorizontalRationalResidueJacobian
    change φ _ = φ u * φ _
    rw [← map_mul]
    congr 1
    exact actualHorizontalResidueJacobian_Cartier C E j a x y V hx hy hj ha
  · exact actualHorizontalRationalResidueJacobian_ne_zero C E V (j,a,y) hy hj ha
  · exact actualHorizontalRationalResidueJacobian_ne_zero C E V (j,a,x) hx hj ha

end ArithCoh.Faltings.RiemannRochConstruction
