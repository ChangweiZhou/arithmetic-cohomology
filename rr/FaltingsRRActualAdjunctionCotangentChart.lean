import FaltingsRRActualNativeCartierPointIdeal
import FaltingsRRActualPrescribedAdjunctionChart
import FaltingsRRActualGreenCotangentCoefficient

/-! SAME original arithmetic Cartier equation on a produced common principal
open lying inside the actual cotangent-frame domain. Immediate consumer:
original Green coefficient → SAME cotangent point norm → native Gram/degree.
No point-ideal, derivative, chart comparison or metric premise is supplied. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
namespace ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar
private theorem commonInsideCotangent {X : Scheme} {U V O : X.Opens}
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
local notation "L" => (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).affineOpen

include hj ha hmV

/-- Actual Cartier generator and actual cotangent frame live on one
PRODUCED common principal chart around the genuine arithmetic support. -/
theorem nativeArithmeticAdjunctionCotangentChart_exists
    (O : (X).Opens) (hmO : (p).val default ∈ O) :
    ∃ (g : Γ(X,fibreOpen C σ V.1))
      (a : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth p)
      (_hm : (p).val default ∈ (X).basicOpen g),
      (X).basicOpen g = (X).basicOpen a ∧
      (X).basicOpen g ≤ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth p ∧
      (X).basicOpen g ≤ O ∧
      (p).val.ker.ideal ⟨(X).basicOpen g,(fibreOpen_isAffine C σ V.1 V.2).basicOpen g⟩ =
        Ideal.span {ambientToFibre C σ V.1 ((X).basicOpen_le g)
          (actualResidueAmbientEquation C E k V hV)} := by
  obtain ⟨g₀,a₀,hm₀,he₀,hI₀⟩ := nativeArithmeticPointIdeal_exists C E σ hSmooth i V k hV hj ha hmV
  let U₀ := (X).basicOpen g₀
  let T := cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth p
  have hpL : (p).val default ∈ L := (X).basicOpen_le a₀ (he₀ ▸ hm₀)
  have hpO : (p).val default ∈ U₀ ⊓ (T ⊓ O) :=
    ⟨hm₀,⟨cotangentFrameDom_mem C.toProjectiveFlatRelativeCurve σ hSmooth p,hmO⟩⟩
  obtain ⟨g,a,he,hm,hle⟩ := commonInsideCotangent
    (fibreOpen_isAffine C σ V.1 V.2)
    (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).isAffineOpen
    ((p).val default) hmV hpL hpO
  let U := (X).basicOpen g
  let hU := (fibreOpen_isAffine C σ V.1 V.2).basicOpen g
  let h10 : U ≤ U₀ := hle.trans inf_le_left
  let ρ : Γ(X,U₀) →+* Γ(X,U) := resO h10
  refine ⟨g,a,hm,he,hle.trans (inf_le_right.trans inf_le_left),hle.trans (inf_le_right.trans inf_le_right),?_⟩
  calc
    (p).val.ker.ideal ⟨U,hU⟩ =
        ((p).val.ker.ideal ⟨U₀,(fibreOpen_isAffine C σ V.1 V.2).basicOpen g₀⟩).map ρ :=
      ((p).val.ker.map_ideal (U := ⟨U,hU⟩)
        (V := ⟨U₀,(fibreOpen_isAffine C σ V.1 V.2).basicOpen g₀⟩) h10).symm
    _ = _ := by
      rw [hI₀,Ideal.map_span,Set.image_singleton]
      rw [show ρ (ambientToFibre C σ V.1 ((X).basicOpen_le g₀)
        (actualResidueAmbientEquation C E k V hV)) =
        ambientToFibre C σ V.1 ((X).basicOpen_le g) (actualResidueAmbientEquation C E k V hV) from
        ambientToFibre_restrict C σ V.1 ((X).basicOpen_le g₀) h10 _]
end ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar
