import RequestProject.Jorgenson.OmegaAdjKaehler.ActualAdjunctionNondegeneracy
import RequestProject.Jorgenson.OmegaAdjKaehler.CoordinateDifferentialBasis
import RequestProject.Jorgenson.OmegaAdjKaehler.AtlasData

/-! Genuine adjunction charts exist at every smooth complex point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Archimedean.AffineSchemePoint
open ArithCoh.Jorgenson.DeligneDualLine
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance existenceClosed : IsClosedImmersion C.embedding := C.closed
local instance existenceComplexAlgebra (Z : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) :
    Algebra ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, Z) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) Z

theorem nonempty_adjunctionChart (c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :
    Nonempty (AdjunctionChart C σ hSmooth c) := by
  classical
  let x := (complexFibreι C.toProjectiveFlatRelativeCurve σ) (c.val default)
  have hx : x ∈ ⨆ j, C.embedding ⁻¹ᵁ C.regularImmersion.U j := by
    rw [C.regularImmersion.cover]
    trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  have hxa : C.embedding x ∈ ⨆ a, standardOpen (𝓞 K) C.dimension a := by
    rw [standardOpen_covers]
    trivial
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hxa
  obtain ⟨f, hf, hxf⟩ := (standardOpen_isAffine (𝓞 K) C.dimension a).exists_basicOpen_le
    ⟨C.embedding x, (show C.embedding x ∈ C.regularImmersion.U j ⊓
      standardOpen (𝓞 K) C.dimension a from ⟨hj, ha⟩)⟩ ha
  let V := (space (𝓞 K) C.dimension).basicOpen f
  have hV : IsAffineOpen V := (standardOpen_isAffine (𝓞 K) C.dimension a).basicOpen f
  have hVj : V ≤ C.regularImmersion.U j := hf.trans inf_le_left
  have hVa : V ≤ standardOpen (𝓞 K) C.dimension a := hf.trans inf_le_right
  have hcV : c.val default ∈ fibreOpen C σ V := hxf
  obtain ⟨g, hg, hcg⟩ := (fibreOpen_isAffine C σ V hV).exists_basicOpen_le
    ⟨_, cotangentFrameDom_mem C.toProjectiveFlatRelativeCurve σ hSmooth c⟩ hcV
  let Z := (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g
  have hZ : IsAffineOpen Z := (fibreOpen_isAffine C σ V hV).basicOpen g
  have hφ := hg.trans (cotangentFrameDom_le C.toProjectiveFlatRelativeCurve σ hSmooth c)
  obtain ⟨δ, hδ⟩ := exists_isAdjunctionDerivation C σ j a hV hVj hVa g
  let q := complexRationalPointLift C.toProjectiveFlatRelativeCurve σ Z c hcg
  have hn := actual_adjunction_coordinate_ne_zero C σ V hV g q j a hVj hVa
    (coordinateDifferentialBasis C.toProjectiveFlatRelativeCurve σ hSmooth c Z hZ hg)
    _ (coordinateDifferentialBasis_apply C.toProjectiveFlatRelativeCurve σ hSmooth c Z hZ hg) δ hδ
  change toAffineComplexPoint (complexFibreMap C.toProjectiveFlatRelativeCurve σ) hZ q _ ≠ 0 at hn
  rw [toAffineComplexPoint_apply] at hn
  have hm := (sectionEvaluation_ne_zero_iff_mem_basicOpen
    (complexFibreMap C.toProjectiveFlatRelativeCurve σ) q _).mp hn
  have hq : q.val ≫ Z.ι = c.val := congrArg Subtype.val
    (complexRationalPointLift_inclusion C.toProjectiveFlatRelativeCurve σ Z c hcg)
  rw [hq] at hm
  exact ⟨⟨j, a, V, hV, hVj, hVa, g, hφ, δ, hδ, hm⟩⟩

end ArithCoh.Jorgenson.OmegaAdjKaehler
