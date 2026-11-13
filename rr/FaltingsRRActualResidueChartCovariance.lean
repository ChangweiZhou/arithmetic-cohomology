import FaltingsRRActualResidueGlobalTraceDual

/-! Actual original chart covariance, consumed by global SAME residueH0 /
trace-dual lattice descent and its minimal finite norm in
actualRRHorizontalConstant_canonical_restriction, then intrinsic Faltings–RR.
No chosen-chart metric is substituted for the final intrinsic endpoint. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Geom
open ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- Changing the PN chart preserves the SAME original Cartier generator. -/
theorem actualResidueCartierEquation_PN (j : C.regularImmersion.ι)
    (a b : Fin (C.dimension + 1)) (x : C.X) (W : C.X.Opens)
    (ha : W ≤ actualResidueFrameOpen C E (j,a,x))
    (hb : W ≤ actualResidueFrameOpen C E (j,b,x)) :
    actualResidueCartierEquation C E (j,a,x) W ha =
      actualResidueCartierEquation C E (j,b,x) W hb := by
  unfold actualResidueCartierEquation actualResidueCartierNativeBasis
  rfl

/-- SAME original residue Jacobian has the EXACT PN canonical-line cocycle,
with independent chosen ambient Cartier lifts eliminated geometrically. -/
theorem actualHorizontalResidueJacobian_PN (j : C.regularImmersion.ι)
    (a b : Fin (C.dimension + 1)) (x : C.X)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hVa : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (j,a,x))
    (hVb : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (j,b,x))
    (hj : V.1 ≤ C.regularImmersion.U j)
    (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension a)
    (hb : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension b) :
    actualHorizontalResidueJacobian C E (j,a,x) V hVa hj ha =
      (E.ι ≫ C.embedding).app V.1
        (resO (le_inf ha hb)
          ((ArithCoh.Projective.coordinatePowerCocycle (𝓞 K) C.dimension
            (-((C.dimension + 1 : ℕ) : ℤ))).transition a b)) *
      actualHorizontalResidueJacobian C E (j,b,x) V hVb hj hb := by
  let tA := actualResidueAmbientEquation C E (j,a,x) V hVa
  let tB := actualResidueAmbientEquation C E (j,b,x) V hVb
  have ht : C.embedding.app V.1 tA = C.embedding.app V.1 tB :=
    (actualResidueAmbientEquation_lifts C E (j,a,x) V hVa).trans
      ((actualResidueCartierEquation_PN C E j a b x _ hVa hVb).trans
        (actualResidueAmbientEquation_lifts C E (j,b,x) V hVb).symm)
  have hJ := actualResidueJacobian_lift_independent C (j,a,x) V hj ha tA tB ht
  unfold actualHorizontalResidueJacobian
  change (E.ι ≫ C.embedding).app V.1 (ambientJacobian C j a hj ha tA) = _
  calc
    _ = (E.ι ≫ C.embedding).app V.1 (ambientJacobian C j a hj ha tB) := by
      simp only [Scheme.Hom.comp_app,CommRingCat.hom_comp,RingHom.coe_comp,Function.comp_apply]
      exact congrArg (E.ι.app (C.embedding ⁻¹ᵁ V.1)) hJ
    _ = _ := by
      rw [ambientJacobian_chart C j a b hj ha hb tB,map_mul]

/-- EXACT original Cartier-frame transition on an original common open. -/
def actualResidueCartierTransition (x y : C.X) (W : C.X.Opens)
    (hx : W ≤ ArithCoh.SerreLambda.lineInverseCover (immersionIdealSheaf E.ι) E.cartier x)
    (hy : W ≤ ArithCoh.SerreLambda.lineInverseCover (immersionIdealSheaf E.ι) E.cartier y) : Γ(C.X,W) :=
  lineTransition (ArithCoh.SerreLambda.lineInverseOriginalCoordinates
    (immersionIdealSheaf E.ι) E.cartier x)
    (ArithCoh.SerreLambda.lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier y)
    W hx hy

/-- The SAME actual Cartier scalar transforms by its ORIGINAL line-frame
transition, fixing the multiplier consumed by the Jacobian covariance. -/
theorem actualResidueCartierEquation_transition (j : C.regularImmersion.ι)
    (a : Fin (C.dimension + 1)) (x y : C.X) (W : C.X.Opens)
    (hx : W ≤ actualResidueFrameOpen C E (j,a,x))
    (hy : W ≤ actualResidueFrameOpen C E (j,a,y)) :
    actualResidueCartierEquation C E (j,a,y) W hy =
      actualResidueCartierTransition C E x y W (hx.trans inf_le_right) (hy.trans inf_le_right) *
        actualResidueCartierEquation C E (j,a,x) W hx := by
  let u := actualResidueCartierTransition C E x y W (hx.trans inf_le_right) (hy.trans inf_le_right)
  have hsec : actualResidueCartierGenerator C E (j,a,y) W hy =
      u • actualResidueCartierGenerator C E (j,a,x) W hx := by
    apply ((ArithCoh.SerreLambda.lineInverseOriginalCoordinates
      (immersionIdealSheaf E.ι) E.cartier x).e W (hx.trans inf_le_right)).injective
    rw [map_smul]
    simp only [actualResidueCartierGenerator,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
    rfl
  rw [actualResidueCartierEquation_original_section,actualResidueCartierEquation_original_section,hsec,map_smul]
  rfl

private theorem derivative_product_mod {k R S : Type}
    [CommRing k] [CommRing R] [CommRing S] [Algebra k R]
    (D : Derivation k R R) (φ : R →+* S) (u t : R) (ht : φ t = 0) :
    φ (D (u * t)) = φ u * φ (D t) := by
  rw [D.leibniz,map_add]
  simp only [smul_eq_mul,map_mul,ht,zero_mul,add_zero]

/-- Changing the genuine Cartier frame multiplies SAME geometric residueJ
by EXACT original Cartier transition; the t·du term vanishes on actual E. -/
theorem actualHorizontalResidueJacobian_Cartier (j : C.regularImmersion.ι)
    (a : Fin (C.dimension + 1)) (x y : C.X)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hx : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (j,a,x))
    (hy : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (j,a,y))
    (hj : V.1 ≤ C.regularImmersion.U j)
    (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension a) :
    actualHorizontalResidueJacobian C E (j,a,y) V hy hj ha =
      (show Γ(E.D,(E.ι ≫ C.embedding) ⁻¹ᵁ V.1) from
        E.ι.app (C.embedding ⁻¹ᵁ V.1)
          (actualResidueCartierTransition C E x y _ (hx.trans inf_le_right) (hy.trans inf_le_right))) *
      actualHorizontalResidueJacobian C E (j,a,x) V hx hj ha := by
  letI : IsClosedImmersion C.embedding := C.closed
  letI := ambientAlgebra C V.1
  let W := C.embedding ⁻¹ᵁ V.1
  let u := actualResidueCartierTransition C E x y W (hx.trans inf_le_right) (hy.trans inf_le_right)
  obtain ⟨ru,hru⟩ := C.embedding.app_surjective V.1 V.2 u
  let tA := actualResidueAmbientEquation C E (j,a,x) V hx
  let tB := actualResidueAmbientEquation C E (j,a,y) V hy
  let D := ambientJacobian C j a hj ha
  let φ := ((E.ι ≫ C.embedding).app V.1).hom
  have hφ (r) : φ r = E.ι.app W (C.embedding.app V.1 r) := by
    simp only [φ,Scheme.Hom.comp_app,CommRingCat.hom_comp,RingHom.coe_comp,Function.comp_apply]
    rfl
  have ht : C.embedding.app V.1 tB = C.embedding.app V.1 (ru * tA) := by
    rw [map_mul,hru,actualResidueAmbientEquation_lifts,actualResidueAmbientEquation_lifts]
    exact actualResidueCartierEquation_transition C E j a x y W hx hy
  have hJ := actualResidueJacobian_lift_independent C (j,a,y) V hj ha tB (ru * tA) ht
  have hJeq : φ (D tB) = φ (D (ru * tA)) := by
    rw [hφ,hφ]
    exact congrArg (E.ι.app W) hJ
  have ht0 : φ tA = 0 := by
    rw [hφ,actualResidueAmbientEquation_lifts]
    apply RingHom.mem_ker.mp
    rw [actualResidueCartierEquation_kernel C E (j,a,x) W hx]
    exact Ideal.mem_span_singleton_self _
  have hruφ : φ ru = E.ι.app W u := by rw [hφ,hru]
  unfold actualHorizontalResidueJacobian
  change φ (D tB) = (show Γ(E.D,(E.ι ≫ C.embedding) ⁻¹ᵁ V.1) from E.ι.app W u) * φ (D tA)
  rw [hJeq,derivative_product_mod D φ ru tA ht0,hruφ]

end ArithCoh.Faltings.RiemannRochConstruction
