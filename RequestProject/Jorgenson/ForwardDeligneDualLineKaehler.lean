import RequestProject.Jorgenson.ForwardDeligneDualLineDerivative
import RequestProject.Jorgenson.ForwardDeligneDualLineTransport
import RequestProject.Archimedean.ComplexFibreCotangentSheafFrames

/-!
# A sheaf comparison with the Kähler sheaf gives a derivative frame atlas

For any line `M` on the arithmetic curve and any isomorphism of X_σ-modules
`e : complexLine C σ M ≅ (complexFibreMap C σ).kaehler`, the coordinate differentials
`d φ_c` of the chosen charts (`complexFibreCotangentCoordinateSection`), which are genuine
sheaf frames near every point (`complexFibreGlobalTransition_exists_cotangentSheafFrames`),
transport along `e` to a `DerivativeFrameAtlas C σ hSmooth M`
(`derivativeFrameAtlasOfKaehlerIso`).

Consequently (with `ForwardDeligneDualLineDerivative`) such an isomorphism for
`M = omegaAdj C` gives frames of `L' = omegaAdj ⊗ L⁻¹` whose coefficients obey exactly the
complementary transformation law (`complexFibreLineFrameCoefficient_kaehlerSerreIndex`).

Also: `sectionFrame s h`, the actual `ModuleTrivialOn` frame determined by a section `s`
with `IsFrameOn s U`, and its transitions (`lineTransition_sectionFrame`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Curves ArithCoh.Geom
open ArithCoh.Archimedean ArithCoh.Archimedean.AffineSchemePoint

namespace ArithCoh.Jorgenson.DeligneDualLine

section SectionFrame

variable {X : Scheme.{0}} {M : X.Modules} {U : X.Opens}

/-- Multiplication against a restricted frame section, as a linear equivalence. -/
def sectionFrameEquiv (s : Γ(M, U)) (h : Scheme.Modules.IsFrameOn s U) (W : X.Opens)
    (hW : W ≤ U) : Γ(X, W) ≃ₗ[Γ(X, W)] Γ(M, W) :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton Γ(X, W) Γ(M, W) (M.presheaf.map (homOfLE hW).op s))
    (h hW hW)

theorem sectionFrameEquiv_apply (s : Γ(M, U)) (h : Scheme.Modules.IsFrameOn s U)
    (W : X.Opens) (hW : W ≤ U) (g : Γ(X, W)) :
    sectionFrameEquiv s h W hW g = g • M.presheaf.map (homOfLE hW).op s := rfl

/-- The actual frame determined by a section which is a frame on `U`. -/
def sectionFrame (s : Γ(M, U)) (h : Scheme.Modules.IsFrameOn s U) : ModuleTrivialOn M U where
  e W hW := (sectionFrameEquiv s h W hW).symm
  res W W' hW h' t := by
    apply (sectionFrameEquiv s h W' (h'.trans hW)).injective
    rw [LinearEquiv.apply_symm_apply, sectionFrameEquiv_apply]
    conv_lhs => rw [← (sectionFrameEquiv s h W hW).apply_symm_apply t, sectionFrameEquiv_apply]
    rw [Scheme.Modules.map_smul]
    congr 1
    rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
    rfl

/-- Transitions of section frames: the unique coefficient of the second section in the first. -/
theorem lineTransition_sectionFrame {V : X.Opens} (s : Γ(M, U))
    (h : Scheme.Modules.IsFrameOn s U) (s' : Γ(M, V)) (h' : Scheme.Modules.IsFrameOn s' V)
    (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) (g : Γ(X, W))
    (hg : g • M.presheaf.map (homOfLE hU).op s = M.presheaf.map (homOfLE hV).op s') :
    lineTransition (sectionFrame s h) (sectionFrame s' h') W hU hV = g := by
  change (sectionFrameEquiv s h W hU).symm ((sectionFrameEquiv s' h' W hV).symm.symm 1) = g
  rw [LinearEquiv.symm_symm, LinearEquiv.symm_apply_eq, sectionFrameEquiv_apply,
    sectionFrameEquiv_apply, one_smul, hg]

end SectionFrame

section Atlas

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance kaehlerAtlasPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- A principal chart point carrying the global coordinate of a genuine point is that point. -/
theorem principalChart_point_eq (c p : ComplexRationalPoint C σ)
    (hp : p ∈ (complexFibreGlobalChartAt C σ hSmooth c).source)
    (Z : (complexFibre C σ).Opens) (i₀ : Z ≤ (complexFibreChosenChart C σ hSmooth c).affineOpen)
    (a₀ : ComplexFibreChartSectionRing C σ hSmooth c) (hZ₀ : Z = (complexFibre C σ).basicOpen a₀)
    (r : ComplexFibreAffinePoint C σ Z)
    (hanchor : (complexFibrePrincipalChart C σ hSmooth c Z i₀ a₀ hZ₀ r) r =
      complexFibreGlobalChartAt C σ hSmooth c p)
    (hs : r ∈ (complexFibrePrincipalChart C σ hSmooth c Z i₀ a₀ hZ₀ r).source) :
    ComplexFibreAffinePoint.toComplexRationalPoint C σ Z r = p := by
  let d := complexFibrePrincipalChart C σ hSmooth c Z i₀ a₀ hZ₀ r
  have hzt : complexFibreGlobalChartAt C σ hSmooth c p ∈ d.target := by
    rw [← hanchor]; exact d.map_source hs
  have hsymm : d.symm (complexFibreGlobalChartAt C σ hSmooth c p) = r := by
    rw [← hanchor]; exact d.left_inv hs
  have h := complexFibreGlobalChartAt_restrictChart_symm C σ hSmooth c i₀
    (isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
      (complexFibreChosenChart C σ hSmooth c).isAffineOpen a₀ i₀ hZ₀) r hzt
  change _ = ComplexFibreAffinePoint.toComplexRationalPoint C σ Z
    (d.symm (complexFibreGlobalChartAt C σ hSmooth c p)) at h
  rw [hsymm, (complexFibreGlobalChartAt C σ hSmooth c).left_inv hp] at h
  exact h.symm

/-- The coordinate differential at `c` is a genuine Kähler frame on a neighborhood of `c`. -/
theorem exists_cotangentFrameNbhd (c : ComplexRationalPoint C σ) :
    ∃ (Z : (complexFibre C σ).Opens) (i : Z ≤ (complexFibreChosenChart C σ hSmooth c).affineOpen),
      c.val default ∈ Z ∧
        Scheme.Modules.IsFrameOn (complexFibreCotangentCoordinateSection C σ hSmooth c Z i) Z := by
  have hc := complexFibreGlobalChartAt_mem_source C σ hSmooth c
  have hz : complexFibreGlobalChartAt C σ hSmooth c c ∈
      ((complexFibreGlobalChartAt C σ hSmooth c).symm.trans
        (complexFibreGlobalChartAt C σ hSmooth c)).source := by
    refine ⟨(complexFibreGlobalChartAt C σ hSmooth c).map_source hc, ?_⟩
    change (complexFibreGlobalChartAt C σ hSmooth c).symm
      (complexFibreGlobalChartAt C σ hSmooth c c) ∈ (complexFibreGlobalChartAt C σ hSmooth c).source
    rw [(complexFibreGlobalChartAt C σ hSmooth c).left_inv hc]
    exact hc
  obtain ⟨Z, _, i₀, _, a₀, _, hZ₀, _, r, _, _, _, _, hf₀, _, hanchor, hs₀, _, _⟩ :=
    complexFibreGlobalTransition_exists_cotangentSheafFrames C σ hSmooth c c _ hz
  refine ⟨Z, i₀, ?_, hf₀⟩
  rw [← principalChart_point_eq C σ hSmooth c c hc Z i₀ a₀ hZ₀ r hanchor hs₀]
  exact (ComplexFibreAffinePoint.mem_range_toComplexRationalPoint_iff C σ Z _).mp ⟨r, rfl⟩

/-- The chosen frame neighborhood of the coordinate differential at `c`. -/
def cotangentFrameDom (c : ComplexRationalPoint C σ) : (complexFibre C σ).Opens :=
  Classical.choose (exists_cotangentFrameNbhd C σ hSmooth c)

theorem cotangentFrameDom_le (c : ComplexRationalPoint C σ) :
    cotangentFrameDom C σ hSmooth c ≤ (complexFibreChosenChart C σ hSmooth c).affineOpen :=
  Classical.choose (Classical.choose_spec (exists_cotangentFrameNbhd C σ hSmooth c))

theorem cotangentFrameDom_mem (c : ComplexRationalPoint C σ) :
    c.val default ∈ cotangentFrameDom C σ hSmooth c :=
  (Classical.choose_spec (Classical.choose_spec (exists_cotangentFrameNbhd C σ hSmooth c))).1

theorem cotangentFrameDom_isFrameOn (c : ComplexRationalPoint C σ) :
    Scheme.Modules.IsFrameOn (complexFibreCotangentCoordinateSection C σ hSmooth c
      (cotangentFrameDom C σ hSmooth c) (cotangentFrameDom_le C σ hSmooth c))
      (cotangentFrameDom C σ hSmooth c) :=
  (Classical.choose_spec (Classical.choose_spec (exists_cotangentFrameNbhd C σ hSmooth c))).2

/-- The actual Kähler frame `d φ_c` near `c`. -/
def cotangentFrame (c : ComplexRationalPoint C σ) :
    ModuleTrivialOn (complexFibreMap C σ).kaehler (cotangentFrameDom C σ hSmooth c) :=
  sectionFrame _ (cotangentFrameDom_isFrameOn C σ hSmooth c)

/-- **The evaluated transitions of the coordinate-differential frames are the chart
derivatives**, at every genuine point of both frame domains and both chart sources. -/
theorem evaluatedLineTransition_cotangentFrame (c c' p : ComplexRationalPoint C σ)
    (h : p.val default ∈ cotangentFrameDom C σ hSmooth c)
    (h' : p.val default ∈ cotangentFrameDom C σ hSmooth c')
    (hs : p ∈ (complexFibreGlobalChartAt C σ hSmooth c).source)
    (hs' : p ∈ (complexFibreGlobalChartAt C σ hSmooth c').source) :
    evaluatedLineTransition (complexFibreMap C σ) (cotangentFrame C σ hSmooth c)
        (cotangentFrame C σ hSmooth c') _ inf_le_left inf_le_right
        (complexRationalPointLift C σ _ p ⟨h, h'⟩) =
      deriv ((complexFibreGlobalChartAt C σ hSmooth c).symm.trans
        (complexFibreGlobalChartAt C σ hSmooth c'))
        (complexFibreGlobalChartAt C σ hSmooth c p) := by
  have hz : complexFibreGlobalChartAt C σ hSmooth c p ∈
      ((complexFibreGlobalChartAt C σ hSmooth c).symm.trans
        (complexFibreGlobalChartAt C σ hSmooth c')).source := by
    refine ⟨(complexFibreGlobalChartAt C σ hSmooth c).map_source hs, ?_⟩
    change (complexFibreGlobalChartAt C σ hSmooth c).symm
      (complexFibreGlobalChartAt C σ hSmooth c p) ∈ (complexFibreGlobalChartAt C σ hSmooth c').source
    rw [(complexFibreGlobalChartAt C σ hSmooth c).left_inv hs]
    exact hs'
  obtain ⟨Z, hZ, i₀, i₁, a₀, a₁, hZ₀, hZ₁, r, b₀, b₁, hb₀, hb₁, hf₀, hf₁, hanchor, hs₀, hs₁,
    ht⟩ := complexFibreGlobalTransition_exists_cotangentSheafFrames C σ hSmooth c c' _ hz
  have hr := principalChart_point_eq C σ hSmooth c p hs Z i₀ a₀ hZ₀ r hanchor hs₀
  have hpZ : p.val default ∈ Z := by
    rw [← hr]
    exact (ComplexFibreAffinePoint.mem_range_toComplexRationalPoint_iff C σ Z _).mp ⟨r, rfl⟩
  let D := cotangentFrameDom C σ hSmooth c
  let D' := cotangentFrameDom C σ hSmooth c'
  let W : (complexFibre C σ).Opens := D ⊓ D' ⊓ Z
  have hWZ : W ≤ Z := inf_le_right
  have hWD : W ≤ D := inf_le_left.trans inf_le_left
  have hWD' : W ≤ D' := inf_le_left.trans inf_le_right
  let q := complexRationalPointLift C σ W p ⟨⟨h, h'⟩, hpZ⟩
  have hq := complexRationalPointLift_inclusion C σ W p ⟨⟨h, h'⟩, hpZ⟩
  have hlift : complexRationalPointLift C σ (D ⊓ D') p ⟨h, h'⟩ =
      mapOfLE (complexFibreMap C σ) (inf_le_left : W ≤ D ⊓ D') q :=
    complexRationalPointLift_eq C σ _ p _ _
      ((ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE C σ _ q).trans hq)
  have hqr : mapOfLE (complexFibreMap C σ) hWZ q = r := by
    apply ComplexFibreAffinePoint.toComplexRationalPoint_injective C σ Z
    rw [ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE, hq, hr]
  rw [hlift, evaluatedLineTransition_mapOfLE]
  -- the coefficient on `Z`
  let a := affineKaehlerFrameCoordinate (complexFibreMap C σ) Z hZ b₀ Z le_rfl
    (complexFibreCotangentCoordinateSection C σ hSmooth c' Z i₁)
  have hsec₀ : (complexFibreMap C σ).kaehlerToSections Z (b₀ 0) =
      complexFibreCotangentCoordinateSection C σ hSmooth c Z i₀ := by
    rw [hb₀]; rfl
  have ha := affineKaehlerFrameCoordinate_smul (complexFibreMap C σ) Z hZ b₀ Z le_rfl
    (complexFibreCotangentCoordinateSection C σ hSmooth c' Z i₁)
  rw [hsec₀, complexFibreCotangentCoordinateSection_restrict] at ha
  have haW := congrArg ((complexFibreMap C σ).kaehler.presheaf.map (homOfLE hWZ).op) ha
  rw [Scheme.Modules.map_smul, complexFibreCotangentCoordinateSection_restrict,
    complexFibreCotangentCoordinateSection_restrict] at haW
  have htr : lineTransition (cotangentFrame C σ hSmooth c) (cotangentFrame C σ hSmooth c') W
      hWD hWD' = resO hWZ a := by
    apply lineTransition_sectionFrame
    rw [complexFibreCotangentCoordinateSection_restrict,
      complexFibreCotangentCoordinateSection_restrict]
    exact haW
  unfold evaluatedLineTransition
  rw [htr]
  change sectionEvaluation (complexFibreMap C σ) q (affineSectionRestriction hWZ a) = _
  rw [← sectionEvaluation_mapOfLE, hqr]
  rw [← ht]

/-- **A comparison isomorphism with the Kähler sheaf gives a derivative frame atlas.** -/
def derivativeFrameAtlasOfKaehlerIso {M : C.X.Modules}
    (e : complexLine C σ M ≅ (complexFibreMap C σ).kaehler) :
    DerivativeFrameAtlas C σ hSmooth M where
  dom := cotangentFrameDom C σ hSmooth
  frame c := transportFrame e (cotangentFrame C σ hSmooth c)
  mem := cotangentFrameDom_mem C σ hSmooth
  transition c c' p h h' hs hs' := by
    rw [complexLineTransitionAt_transportFrame]
    exact evaluatedLineTransition_cotangentFrame C σ hSmooth c c' p h h' hs hs'

end Atlas

section Serre

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (L : C.X.Modules) (hL : LocallyRankOne L)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (e : complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C) ≅
    (complexFibreMap C.toProjectiveFlatRelativeCurve σ).kaehler)

local notation "C₀" => C.toProjectiveFlatRelativeCurve

local instance kaehlerSerrePointTopology :
    TopologicalSpace (ComplexRationalPoint C₀ σ) := complexRationalPointTopology C₀ σ

/-- **(2), conditional on the adjunction isomorphism on X_σ.** Given
`e : complexLine (omegaAdj C) ≅ Ω¹_{X_σ}`, the gauge-fixed frames of `L'` built from the
coordinate differentials have coefficients `(coeff_L)⁻¹ * deriv (chart transition)`,
exactly the transformation law of `ComplexFibreComplementaryHolomorphicSections`. -/
theorem complexFibreLineFrameCoefficient_kaehlerSerreIndex
    (c c' : ComplexRationalPoint C₀ σ) {O O' : C.X.Opens} (Ω : ModuleTrivialOn (omegaAdj C) O)
    (Ω' : ModuleTrivialOn (omegaAdj C) O') (x y : C.X)
    (hO : O ≤ lineInverseCover L hL x) (hO' : O' ≤ lineInverseCover L hL y)
    (hc : c.val default ∈ complexFibreι C₀ σ ⁻¹ᵁ O)
    (hc' : c'.val default ∈ complexFibreι C₀ σ ⁻¹ᵁ O') (z : ℂ) :
    let Dat := derivativeFrameAtlasOfKaehlerIso C₀ σ hSmooth e
    complexFibreLineFrameCoefficient C₀ σ hSmooth _
        (derivSerreIndex C σ L hL hSmooth Dat c Ω x hO hc)
        (derivSerreIndex C σ L hL hSmooth Dat c' Ω' y hO' hc') z =
      (complexFibreLineFrameCoefficient C₀ σ hSmooth _
          (derivBaseIndex C σ L hL hSmooth Dat c x hO hc)
          (derivBaseIndex C σ L hL hSmooth Dat c' y hO' hc') z)⁻¹ *
        deriv ((complexFibreLineFrameChart C₀ σ hSmooth _
            (derivSerreIndex C σ L hL hSmooth Dat c Ω x hO hc)).symm.trans
          (complexFibreLineFrameChart C₀ σ hSmooth _
            (derivSerreIndex C σ L hL hSmooth Dat c' Ω' y hO' hc'))) z :=
  complexFibreLineFrameCoefficient_derivSerreIndex C σ L hL hSmooth _ c c' Ω Ω' x y hO hO'
    hc hc' z

end Serre

end ArithCoh.Jorgenson.DeligneDualLine
