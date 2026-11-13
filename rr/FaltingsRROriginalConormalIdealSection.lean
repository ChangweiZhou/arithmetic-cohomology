import FaltingsRROriginalRefinedConormalIdeal
import FaltingsRROriginalIdealAffineSectionComposition

/-! SOURCE ONLY / UNCOMPILED. Actual original conormal sections coming from
the ideal pullback-unit are read through the SAME refined affine ideal
presentation, on their original open. The atlas equation need not extend
across the entire standard projective chart. -/
noncomputable section
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension + 1)) {T : CommRingCat.{0}}
  (h : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T)
  [IsOpenImmersion (Spec.map h)]
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "U" => standardOpen (𝓞 K) C.dimension i
local notation "hU" => standardOpen_isAffine (𝓞 K) C.dimension i
local notation "I" => immersionIdealSheaf C.embedding
local notation "u" => refinedChartMap C₀ σ i h
local notation "δ" => originalRefinedIdealScalar C σ i h
local instance : IsClosedImmersion C.embedding := C.closed
local instance : (I).IsQuasicoherent := originalClosedImmersionIdeal_isQuasicoherent C.embedding

/-- The open membership used by the original affine ideal receiver is the
actual geometric factorization of the given refined chart. -/
theorem originalRefinedIdealSection_top (V : (space (𝓞 K) C.dimension).Opens)
    (hV : ⊤ ≤ (u ≫ complexFibreι C₀ σ) ⁻¹ᵁ (C.embedding ⁻¹ᵁ V)) :
    ⊤ ≤ (Spec.map δ ≫ (hU).fromSpec) ⁻¹ᵁ V := by
  rw [← originalRefinedConormalIdeal_square C σ i h]
  exact hV

/-- The complete section comparison. It uses the original ideal adjunction
unit and the original affine presentation, not a comparison hypothesis. -/
theorem originalConormalSectionElement_ideal_unit
    (V : (space (𝓞 K) C.dimension).Opens)
    (hV : ⊤ ≤ (u ≫ complexFibreι C₀ σ) ⁻¹ᵁ (C.embedding ⁻¹ᵁ V))
    (s : Γ(I,V)) :
    originalConormalSectionElement C σ i h (C.embedding ⁻¹ᵁ V) hV
      (((Scheme.Modules.pullbackPushforwardAdjunction C.embedding).unit.app I).app V s) =
    originalRefinedIdealConormalMap C σ i h
      (originalIdealAffinePullbackSection C.embedding U hU δ V
        (originalRefinedIdealSection_top C σ i h V hV) s) := by
  let p := u ≫ complexFibreι C₀ σ
  let e := refinedOriginalPullbackIso C σ T u (immersionConormalSheaf C.embedding)
  let d := originalIdealAffinePullbackIso C.embedding U hU δ
  let m := originalRefinedIdealConormalMap C σ i h
  let x := originalIdealAffinePullbackSection C.embedding U hU δ V
    (originalRefinedIdealSection_top C σ i h V hV) s
  have hu := originalPullbackSectionTop_unit_comp C.embedding p I V hV s
  have hg := pullbackSectionTop_congr
    (originalRefinedConormalIdeal_square C σ i h) I V hV
    (originalRefinedIdealSection_top C σ i h V hV) s
  have hm := congrArg (fun q => q x) (tilde.toOpen_map_app m ⊤)
  have hx : tilde.toOpen _ ⊤ x = d.hom.app ⊤
      (pullbackSectionTop (Spec.map δ ≫ (hU).fromSpec) I V
        (originalRefinedIdealSection_top C σ i h V hV) s) :=
    (tilde.isoTop _).inv_hom_id_apply _
  apply (ConcreteCategory.bijective_of_isIso (tilde.isoTop _).hom).injective
  rw [originalConormalSectionElement,conormalSectionElement,
    Iso.inv_hom_id_apply, originalRefinedConormalIso_ideal]
  dsimp only [refinedOriginalSectionTop,originalRefinedConormalIdealPrefix,
    Iso.trans_hom]
  simp only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,
    Iso.inv_hom_id_apply]
  rw [← hu]
  simp only [Iso.inv_hom_id_app_assoc]
  rw [hg,← hx]
  exact hm

end ArithCoh.Faltings.RiemannRochConstruction
