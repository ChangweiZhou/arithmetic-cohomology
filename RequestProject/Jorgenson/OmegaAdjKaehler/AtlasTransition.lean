import RequestProject.Jorgenson.OmegaAdjKaehler.AtlasData
import RequestProject.Jorgenson.ForwardDeligneDualLineKaehler

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.Archimedean ArithCoh.Curves ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Archimedean.AffineSchemePoint
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance transitionComplexAlgebra (Z : ((complexFibre C.toProjectiveFlatRelativeCurve σ)).Opens) : Algebra ℂ Γ((complexFibre C.toProjectiveFlatRelativeCurve σ), Z) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) Z
local instance : IsClosedImmersion C.embedding := C.closed
local instance transitionPointTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ

variable {C σ hSmooth}

/-- **Main transition law.** -/
theorem AdjunctionChart.frame_transition_value {c c' : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
    (D : AdjunctionChart C σ hSmooth c) (D' : AdjunctionChart C σ hSmooth c')
    (p : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) (h : p.val default ∈ (AdjunctionChart.dom D)) (h' : p.val default ∈ (AdjunctionChart.dom D'))
    (hs : p ∈ (complexFibreGlobalChartAt C.toProjectiveFlatRelativeCurve σ hSmooth c).source)
    (hs' : p ∈ (complexFibreGlobalChartAt C.toProjectiveFlatRelativeCurve σ hSmooth c').source) :
    complexLineTransitionAt C.toProjectiveFlatRelativeCurve σ (L := omegaAdj C)
      (U := AdjunctionChart.dom D) (V := AdjunctionChart.dom D')
      (AdjunctionChart.frame D) (AdjunctionChart.frame D') p h h' =
      deriv ((complexFibreGlobalChartAt C.toProjectiveFlatRelativeCurve σ hSmooth c).symm.trans
        (complexFibreGlobalChartAt C.toProjectiveFlatRelativeCurve σ hSmooth c'))
        (complexFibreGlobalChartAt C.toProjectiveFlatRelativeCurve σ hSmooth c p) := by
  have hz : complexFibreGlobalChartAt C.toProjectiveFlatRelativeCurve σ hSmooth c p ∈
      ((complexFibreGlobalChartAt C.toProjectiveFlatRelativeCurve σ hSmooth c).symm.trans
        (complexFibreGlobalChartAt C.toProjectiveFlatRelativeCurve σ hSmooth c')).source := by
    refine ⟨(complexFibreGlobalChartAt C.toProjectiveFlatRelativeCurve σ hSmooth c).map_source hs, ?_⟩
    change (complexFibreGlobalChartAt C.toProjectiveFlatRelativeCurve σ hSmooth c).symm
      (complexFibreGlobalChartAt C.toProjectiveFlatRelativeCurve σ hSmooth c p) ∈ (complexFibreGlobalChartAt C.toProjectiveFlatRelativeCurve σ hSmooth c').source
    rw [(complexFibreGlobalChartAt C.toProjectiveFlatRelativeCurve σ hSmooth c).left_inv hs]
    exact hs'
  obtain ⟨Z₀, i₀, i₁, a₀, a₁, hZ₀₀, hZ₀₁, r, b₀, b₁, hb₀, hb₁, hanchor, hs₀, hs₁, ht⟩ :=
    complexFibreGlobalTransition_exists_coordinateCotangentFrames C.toProjectiveFlatRelativeCurve σ hSmooth c c' _ hz
  have hr := principalChart_point_eq C.toProjectiveFlatRelativeCurve σ hSmooth c p hs Z₀ i₀ a₀ hZ₀₀ r hanchor hs₀
  have hpZ₀ : p.val default ∈ Z₀ := by
    rw [← hr]
    exact (ComplexFibreAffinePoint.mem_range_toComplexRationalPoint_iff C.toProjectiveFlatRelativeCurve σ Z₀ _).mp ⟨r, rfl⟩
  -- a common ambient affine open
  have hxV : (C.embedding ≫ (𝟙 _)).base ((complexFibreι C.toProjectiveFlatRelativeCurve σ).base (p.val default)) ∈ D.V :=
    ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen_le D.g (D.dom_le h)
  have hxV' : (C.embedding ≫ (𝟙 _)).base ((complexFibreι C.toProjectiveFlatRelativeCurve σ).base (p.val default)) ∈ D'.V :=
    ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen_le D'.g (D'.dom_le h')
  obtain ⟨f, hfle, hxf⟩ := D.hV.exists_basicOpen_le ⟨_, (show _ ∈ D.V ⊓ D'.V from ⟨hxV, hxV'⟩)⟩ hxV
  have hW : IsAffineOpen ((space (𝓞 K) C.dimension).basicOpen f) := D.hV.basicOpen f
  have hWV : (space (𝓞 K) C.dimension).basicOpen f ≤ D.V := hfle.trans inf_le_left
  have hWV' : (space (𝓞 K) C.dimension).basicOpen f ≤ D'.V := hfle.trans inf_le_right
  have hpW : p.val default ∈ fibreOpen C σ ((space (𝓞 K) C.dimension).basicOpen f) := hxf
  obtain ⟨g', hg'le, hpg'⟩ := (fibreOpen_isAffine C σ _ hW).exists_basicOpen_le
    ⟨_, (show p.val default ∈ (AdjunctionChart.dom D) ⊓ (AdjunctionChart.dom D') ⊓ Z₀ from ⟨⟨h, h'⟩, hpZ₀⟩)⟩ hpW
  have hZW : ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen g' ≤ fibreOpen C σ ((space (𝓞 K) C.dimension).basicOpen f) := ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen_le g'
  have hZD : ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen g' ≤ (AdjunctionChart.dom D) := hg'le.trans (inf_le_left.trans inf_le_left)
  have hZD' : ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen g' ≤ (AdjunctionChart.dom D') := hg'le.trans (inf_le_left.trans inf_le_right)
  have hZ0 : ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen g' ≤ Z₀ := hg'le.trans inf_le_right
  obtain ⟨δ1, hδ1⟩ := exists_isAdjunctionDerivation C σ D.j D.a hW (hWV.trans D.hj)
    (hWV.trans D.ha) g'
  obtain ⟨δ2, hδ2⟩ := exists_isAdjunctionDerivation C σ D'.j D'.a hW (hWV'.trans D'.hj)
    (hWV'.trans D'.ha) g'
  have e1 := D.u_restrict (hZD.trans D.dom_le) hZW hWV δ1 hδ1
  have e2 := D'.u_restrict (hZD'.trans D'.dom_le) hZW hWV' δ2 hδ2
  have hcmp := isAdjunctionDerivation_compare C σ D.j D'.j D.a D'.a hW (hWV.trans D.hj)
    (hWV'.trans D'.hj) (hWV.trans D.ha) (hWV'.trans D'.ha) g' δ1 δ2 hδ1 hδ2
  let Z := ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen g'
  let κ := b₀.repr (b₁ 0) 0
  let χ := ambientToFibre C σ ((space (𝓞 K) C.dimension).basicOpen f) hZW
    (resO (le_inf (hWV.trans D.ha) (hWV'.trans D'.ha))
      ((coordinatePowerCocycle (𝓞 K) C.dimension (-((C.dimension + 1 : ℕ) : ℤ))).transition D.a D'.a) *
      (atlasEquationMatrix C.regularImmersion D.j D'.j hW (hWV.trans D.hj) (hWV'.trans D'.hj)).det)
  change δ1 = χ • δ2 at hcmp
  have hκ : b₁ 0 = κ • b₀ 0 := by
    simpa only [Fin.sum_univ_one] using (b₀.sum_repr (b₁ 0)).symm
  letI : Algebra Γ((complexFibre C.toProjectiveFlatRelativeCurve σ), Z₀) Γ((complexFibre C.toProjectiveFlatRelativeCurve σ), Z) := (resO hZ0).toAlgebra
  letI : IsScalarTower ℂ Γ((complexFibre C.toProjectiveFlatRelativeCurve σ), Z₀) Γ((complexFibre C.toProjectiveFlatRelativeCurve σ), Z) :=
    IsScalarTower.of_algebraMap_eq fun z =>
      (congrArg (fun φ => φ.hom z) (affineSectionScalarMap_restrict (complexFibreMap C.toProjectiveFlatRelativeCurve σ) hZ0)).symm
  let d : Derivation ℂ Γ((complexFibre C.toProjectiveFlatRelativeCurve σ), Z₀) Γ((complexFibre C.toProjectiveFlatRelativeCurve σ), Z) := δ2.compAlgebraMap Γ((complexFibre C.toProjectiveFlatRelativeCurve σ), Z₀)
  have hd := congrArg d.liftKaehlerDifferential hκ
  rw [hb₀, hb₁, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at hd
  change δ2 (resO hZ0 (affineSectionRestriction i₁ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth c').coordinate)) =
    resO hZ0 κ * δ2 (resO hZ0 (affineSectionRestriction i₀
      (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth c).coordinate)) at hd
  change δ2 (resO hZ0 (resO i₁
    (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth c').coordinate)) =
      resO hZ0 κ * δ2 (resO hZ0 (resO i₀
        (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth c).coordinate)) at hd
  rw [resO_resO, resO_resO] at hd
  change δ2 (affineSectionRestriction (hZ0.trans i₁)
    (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth c').coordinate) =
      resO hZ0 κ * δ2 (affineSectionRestriction (hZ0.trans i₀)
        (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth c).coordinate) at hd
  have h1 := e1
  rw [hcmp, Derivation.smul_apply, smul_eq_mul] at h1
  have hcancel : resO hZD (↑D.isUnit_u.unit⁻¹) *
      (χ * δ2 (affineSectionRestriction (hZ0.trans i₀)
        (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth c).coordinate)) = 1 := by
    rw [← h1]
    have huval : resO hZD (↑D.isUnit_u.unit) = resO (hZD.trans D.dom_le) D.u := by
      rw [D.isUnit_u.unit_spec, resO_resO]
    rw [← huval, ← map_mul, Units.inv_mul, map_one]
  have hframe : lineTransition (AdjunctionChart.frame D) (AdjunctionChart.frame D') Z hZD hZD' = resO hZ0 κ := by
    rw [AdjunctionChart.frame, AdjunctionChart.frame, lineTransition_scaleFrame,
      lineTransition_mono', fibre_omegaAdjFrame_transition C σ D.j D'.j D.a D'.a hW
        (hWV.trans D.hj) (hWV'.trans D'.hj) (hWV.trans D.ha) (hWV'.trans D'.ha) hZW]
    change resO hZD (↑D.isUnit_u.unit⁻¹) * resO hZD' (↑D'.isUnit_u.unit) * χ = _
    rw [D'.isUnit_u.unit_spec, resO_resO, e2, hd]
    calc
      _ = (resO hZD (↑D.isUnit_u.unit⁻¹) *
        (χ * δ2 (affineSectionRestriction (hZ0.trans i₀)
          (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth c).coordinate))) * resO hZ0 κ := by ring
      _ = _ := by rw [hcancel, one_mul]
  let qZ := complexRationalPointLift C.toProjectiveFlatRelativeCurve σ Z p hpg'
  have hqZ := complexRationalPointLift_inclusion C.toProjectiveFlatRelativeCurve σ Z p hpg'
  have hqr : mapOfLE (complexFibreMap C.toProjectiveFlatRelativeCurve σ) hZ0 qZ = r := by
    apply ComplexFibreAffinePoint.toComplexRationalPoint_injective C.toProjectiveFlatRelativeCurve σ Z₀
    rw [ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE, hqZ, hr]
  rw [complexLineTransitionAt_eq_evaluated C.toProjectiveFlatRelativeCurve σ (AdjunctionChart.frame D) (AdjunctionChart.frame D') p h h' Z hZD hZD' qZ hqZ]
  unfold evaluatedLineTransition
  rw [hframe]
  change sectionEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) qZ
    (affineSectionRestriction hZ0 κ) = _
  rw [← sectionEvaluation_mapOfLE, hqr]
  exact ht

end ArithCoh.Jorgenson.OmegaAdjKaehler
