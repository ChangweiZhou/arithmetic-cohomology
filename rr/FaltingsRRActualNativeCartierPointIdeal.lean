import FaltingsRRActualNativeGreenUnit
import RequestProject.Archimedean.ComplexFibreCartierEquationExistence
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.Geom
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Archimedean.AffineSchemePoint ArithCoh.Jorgenson.OmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar

private theorem common_basicOpen_inside {X : Scheme} {U V O : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (x : X)
    (hxU : x ∈ U) (hxV : x ∈ V) (hxO : x ∈ O) :
    ∃ (f : Γ(X,U)) (g : Γ(X,V)), X.basicOpen f = X.basicOpen g ∧
      x ∈ X.basicOpen f ∧ X.basicOpen f ≤ O := by
  obtain ⟨f₀,hfO,hxf⟩ := hU.exists_basicOpen_le ⟨x,hxO⟩ hxU
  obtain ⟨b,g,hbg,hxb⟩ := exists_basicOpen_le_affine_inter (hU.basicOpen f₀) hV x ⟨hxf,hxV⟩
  obtain ⟨f,hfb⟩ := hU.basicOpen_basicOpen_is_basicOpen f₀ b
  refine ⟨f,g,hfb.trans hbg,?_,?_⟩
  · rwa [hfb]
  · rw [hfb];exact (X.basicOpen_le b).trans hfO

private theorem nativeEvaluation_ker {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of ℂ)) (U : X.Opens) (hU : IsAffineOpen U)
    (q : AffineSchemePoint f U) :
    RingHom.ker (nativeEvaluation f U q) = (q.val ≫ U.ι).ker.ideal ⟨U,hU⟩ := by
  letI := affineSectionAlgebra f U
  have he : (toAffineComplexPoint f hU q).toAlgHom.toRingHom = nativeEvaluation f U q := by
    ext s
    exact toAffineComplexPoint_apply f hU q s
  rw [← he]
  exact affinePointEvaluation_ker_eq_sectionIdeal f (q.val ≫ U.ι) ⟨U,hU⟩ q rfl

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (i : actualHorizontalResidueSupportIndex C E σ)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (k : actualResidueFrameIndex C)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  (hmV : (actualHorizontalResidueSupportPoint C E σ i).val default ∈ fibreOpen C σ V.1)
local notation "X" => complexFibre C.toProjectiveFlatRelativeCurve σ
local notation "p" => actualHorizontalResidueSupportPoint C E σ i
local notation "f" => complexFibreMap C.toProjectiveFlatRelativeCurve σ
local notation "B" => fibreOpen C σ V.1
local notation "L" => (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).affineOpen

include hmV

/-- Original smooth geometry produces the point-ideal frame on a principal
open common to the SAME arithmetic ambient and analytic chart. -/
theorem nativeGreenFrame_exists :
    ∃ (g : Γ(X,B)) (a : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth p)
      (hm : (p).val default ∈ (X).basicOpen g),
      (X).basicOpen g = (X).basicOpen a ∧
      ∃ t : Γ(X,(X).basicOpen g),
        RingHom.ker (nativeEvaluation f ((X).basicOpen g)
          (nativeSupportLift C E σ i ((X).basicOpen g) hm)) = Ideal.span {t} := by
  letI : IsProper f := complexFibreMap_isProper C.toProjectiveFlatRelativeCurve σ
  letI : SmoothOfRelativeDimension 1 f :=
    complexFibreMap_smoothOfRelativeDimensionOne C.toProjectiveFlatRelativeCurve σ hSmooth
  obtain ⟨U,u,hpu,t,_,ht⟩ := section_local_equation f (p).val (p).property ((p).val default)
  have hpL : (p).val default ∈ L := by
    have h := congrArg (fun q : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ => q.val default)
      (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).anchor
    change ((complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).center.val default).val = (p).val default at h
    exact h ▸ ((complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).center.val default).property
  obtain ⟨g,a,he,hm,hle⟩ := common_basicOpen_inside
    (fibreOpen_isAffine C σ V.1 V.2)
    (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).isAffineOpen
    ((p).val default) hmV hpL hpu
  let Z := (X).basicOpen g
  have hZ : IsAffineOpen Z := (fibreOpen_isAffine C σ V.1 V.2).basicOpen g
  let ρ : Γ(X,(X).basicOpen u) →+* Γ(X,Z) := ((X).presheaf.map (homOfLE hle).op).hom
  refine ⟨g,a,hm,he,ρ t,?_⟩
  have hq := congrArg Subtype.val (complexRationalPointLift_inclusion C.toProjectiveFlatRelativeCurve σ Z p hm)
  change (nativeSupportLift C E σ i Z hm).val ≫ Z.ι = (p).val at hq
  rw [nativeEvaluation_ker f Z hZ,hq]
  calc
    (p).val.ker.ideal ⟨Z,hZ⟩ = ((p).val.ker.ideal ((X).affineBasicOpen u)).map ρ :=
      ((p).val.ker.map_ideal (U := ⟨Z,hZ⟩) (V := (X).affineBasicOpen u) hle).symm
    _ = (Ideal.span {t}).map ρ := by rw [ht]
    _ = Ideal.span {ρ t} := by rw [Ideal.map_span,Set.image_singleton];rfl

include hj ha hV
/-- The SAME original arithmetic Cartier equation is itself a generator of
the actual support-point ideal after a produced common principal refinement.
No residue,metric,Jacobian or local-equation comparison is supplied. -/
theorem nativeArithmeticPointIdeal_exists :
    ∃ (g : Γ(X,B)) (a : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth p)
      (_hm : (p).val default ∈ (X).basicOpen g),
      (X).basicOpen g = (X).basicOpen a ∧
      (p).val.ker.ideal ⟨(X).basicOpen g,(fibreOpen_isAffine C σ V.1 V.2).basicOpen g⟩ =
        Ideal.span {ambientToFibre C σ V.1 ((X).basicOpen_le g)
          (actualResidueAmbientEquation C E k V hV)} := by
  obtain ⟨g₀,a₀,hm₀,he₀,tG,hker₀⟩ := nativeGreenFrame_exists C E σ hSmooth i V hmV
  let U₀ := (X).basicOpen g₀
  let hU₀ := (fibreOpen_isAffine C σ V.1 V.2).basicOpen g₀
  obtain ⟨u,hu,hmu,huunit⟩ := nativeCartier_green_unit_neighbourhood C E σ i V k hV hj ha g₀ hm₀ tG hker₀
  have hpu : (p).val default ∈ (X).basicOpen u := by
    have hq := congrArg Subtype.val (complexRationalPointLift_inclusion C.toProjectiveFlatRelativeCurve σ U₀ p hm₀)
    change (nativeSupportLift C E σ i U₀ hm₀).val ≫ U₀.ι = (p).val at hq
    exact (congrArg (fun q : Spec (CommRingCat.of ℂ) ⟶ X => q default ∈ (X).basicOpen u) hq).mp hmu
  have hpL : (p).val default ∈ L := (X).basicOpen_le a₀ (he₀ ▸ hm₀)
  obtain ⟨g,a,he,hm,hle⟩ := common_basicOpen_inside
    (fibreOpen_isAffine C σ V.1 V.2)
    (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).isAffineOpen
    ((p).val default) hmV hpL hpu
  let U₁ := (X).basicOpen g
  let hU₁ := (fibreOpen_isAffine C σ V.1 V.2).basicOpen g
  have h10 : U₁ ≤ U₀ := hle.trans ((X).basicOpen_le u)
  let ρ : Γ(X,U₀) →+* Γ(X,U₁) := resO h10
  have hunit : IsUnit (ρ u) := by
    have h := huunit.map (resO hle)
    change IsUnit (resO hle (resO ((X).basicOpen_le u) u)) at h
    simpa only [ρ,resO_resO] using h
  have hq := congrArg Subtype.val (complexRationalPointLift_inclusion C.toProjectiveFlatRelativeCurve σ U₀ p hm₀)
  change (nativeSupportLift C E σ i U₀ hm₀).val ≫ U₀.ι = (p).val at hq
  have hI₀ : (p).val.ker.ideal ⟨U₀,hU₀⟩ = Ideal.span {tG} := by
    rw [nativeEvaluation_ker f U₀ hU₀,hq] at hker₀
    exact hker₀
  refine ⟨g,a,hm,he,?_⟩
  calc
    (p).val.ker.ideal ⟨U₁,hU₁⟩ = ((p).val.ker.ideal ⟨U₀,hU₀⟩).map ρ :=
      ((p).val.ker.map_ideal (U := ⟨U₁,hU₁⟩) (V := ⟨U₀,hU₀⟩) h10).symm
    _ = (Ideal.span {tG}).map ρ := by rw [hI₀]
    _ = Ideal.span {ρ tG} := by rw [Ideal.map_span,Set.image_singleton]
    _ = Ideal.span {ρ u * ρ tG} := (Ideal.span_singleton_mul_left_unit hunit (ρ tG)).symm
    _ = _ := by
      rw [← map_mul,← hu]
      rw [show ρ (ambientToFibre C σ V.1 ((X).basicOpen_le g₀)
        (actualResidueAmbientEquation C E k V hV)) =
        ambientToFibre C σ V.1 ((X).basicOpen_le g) (actualResidueAmbientEquation C E k V hV) from
        ambientToFibre_restrict C σ V.1 ((X).basicOpen_le g₀) h10 _]
end ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar
