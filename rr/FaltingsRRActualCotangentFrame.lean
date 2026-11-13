import RequestProject.Archimedean.ComplexFibreCotangentSheafFrames
import FaltingsRRActualNativeFibreDerivations

/-! Exact section-frame and chosen actual cotangent-frame bodies from accepted global-e donor. Only imports are narrowed to the already checked native owners. Immediate consumer: actual original Green pole coefficient equals SAME cotangent differential point coefficient. No global-map or metric comparison premise. -/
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


end Atlas
end ArithCoh.Jorgenson.DeligneDualLine
