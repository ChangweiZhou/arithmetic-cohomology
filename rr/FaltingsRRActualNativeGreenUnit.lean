import FaltingsRRActualNativeGreenScalar
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Jorgenson.OmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (k : actualResidueFrameIndex C)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ V.1))
  (hm : (actualHorizontalResidueSupportPoint C E σ i).val default ∈
    (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g)
local notation "U" => (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g
local notation "q" => nativeSupportLift C E σ i U hm
local notation "ε" => nativeEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) U q
local notation "tA" => ambientToFibre C σ V.1
  ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g)
  (actualResidueAmbientEquation C E k V hV)

include hj ha

/-- SAME arithmetic/Green local frame factor;the actual Jacobian nonvanishing
and adjunction derivation are produced,not supplied as comparison data. -/
theorem nativeCartier_green_factor
    (tG : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,U))
    (hker : RingHom.ker ε = Ideal.span {tG}) :
    ∃ u : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,U),
      tA = u * tG ∧ ε u ≠ 0 := by
  have hA : tA ∈ Ideal.span {tG} := by
    rw [← hker]
    exact nativeCartier_zero C E σ i U hm V
      ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) k hV
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton'.mp hA
  have hG : ε tG = 0 := by
    have ht : tG ∈ RingHom.ker ε := by rw [hker];exact Ideal.mem_span_singleton_self tG
    exact ht
  obtain ⟨δ,hδ⟩ := exists_isAdjunctionDerivation C σ k.1 k.2.1 V.2 hj ha g
  refine ⟨u,hu.symm,?_⟩
  intro hzero
  apply nativeJacobian_ne_zero C E σ i U hm V
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) k hV hj ha
  rw [← hδ _,← hu]
  simp only [Derivation.leibniz, smul_eq_mul,map_add,map_mul,hzero,hG,zero_mul,zero_add]

/-- Actual unit neighbourhood of the SAME arithmetic/Green frame change. -/
theorem nativeCartier_green_unit_neighbourhood
    (tG : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,U))
    (hker : RingHom.ker ε = Ideal.span {tG}) :
    ∃ u : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,U),
      tA = u * tG ∧
      ((q).val ≫ (U).ι) default ∈ (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen u ∧
      IsUnit ((complexFibre C.toProjectiveFlatRelativeCurve σ).presheaf.map
        (homOfLE ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le u)).op u) := by
  obtain ⟨u,hu,hn⟩ := nativeCartier_green_factor C E σ i V k hV hj ha g hm tG hker
  refine ⟨u,hu,?_,?_⟩
  · exact (AffineSchemePoint.sectionEvaluation_ne_zero_iff_mem_basicOpen
      (complexFibreMap C.toProjectiveFlatRelativeCurve σ) q u).mp hn
  · exact (complexFibre C.toProjectiveFlatRelativeCurve σ).toRingedSpace.isUnit_res_basicOpen u
end ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar
