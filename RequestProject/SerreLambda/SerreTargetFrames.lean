module

public import RequestProject.SerreLambda.ArithmeticSerreTarget
public import RequestProject.SerreLambda.AffineLineFrameChanges

/-! Actual coordinates for the independently defined geometric Serre target.
The target is represented on a common refinement of the original conormal,
standard canonical, and original line frames. The representation is obtained
from the actual tensor product and actual factor frames. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.Geom ArithCoh.Projective

section ChartCoordinates
variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}

/-- The literal section restriction square, kept opaque before concrete
tensor and chart representations are substituted. -/
theorem serreModuleHom_restrict {F G : X.Modules} (f : F ⟶ G)
    {W W' : X.Opens} (h : W' ≤ W) (s : Γ(F, W)) :
    f.app W' (F.presheaf.map (homOfLE h).op s) =
      G.presheaf.map (homOfLE h).op (f.app W s) :=
  ConcreteCategory.congr_hom (f.mapPresheaf.naturality (homOfLE h).op) s

/-- Direct coordinates on an actual chart-glued line, without a second
normalization through an abstract rank-one frame. -/
def serreChartCoordinates (g : ChartCocycle U) (j : ι) :
    ModuleTrivialOn (chartModule U g) (U j) where
  e W hW := chartSections g j hW
  res W W' hW h s := chartSections_res g j hW h s

/-- Refinement of these coordinates retains the literal original cocycle. -/
theorem serreChartCoordinates_transition (g : ChartCocycle U) (j k : ι)
    {V V' : X.Opens} (hV : V ≤ U j) (hV' : V' ≤ U k)
    (W : X.Opens) (hj : W ≤ V) (hk : W ≤ V') :
    lineTransition ((serreChartCoordinates g j).mono hV)
        ((serreChartCoordinates g k).mono hV') W hj hk =
      resO (le_inf (hj.trans hV) (hk.trans hV')) (g.transition j k) := by
  change chartSections g j (hj.trans hV)
      ((chartSections g k (hk.trans hV')).symm 1) = _
  rw [chartSections_transition g j k
    (le_inf (hj.trans hV) (hk.trans hV')),
    LinearEquiv.apply_symm_apply, mul_one]

end ChartCoordinates

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

/-- A regular-atlas chart, a standard projective chart, and an original line frame. -/
abbrev serreTargetIndex := C.regularImmersion.ι × Fin (C.dimension + 1) × C.X

/-- The common source open used by the actual geometric target frames. -/
def serreTargetCover (t : serreTargetIndex C) : C.X.Opens :=
  (C.embedding ⁻¹ᵁ (C.regularImmersion.U t.1 ⊓ stdOpen (𝓞 K) C.dimension t.2.1)) ⊓
    lineInverseCover L hL t.2.2

theorem serreTargetCover_le_normal (t : serreTargetIndex C) :
    serreTargetCover C L hL t ≤ conormalCover C t.1 :=
  fun _ h => h.1.1

theorem serreTargetCover_le_omega (t : serreTargetIndex C) :
    serreTargetCover C L hL t ≤ C.embedding ⁻¹ᵁ stdOpen (𝓞 K) C.dimension t.2.1 :=
  fun _ h => h.1.2

theorem serreTargetCover_le_inverse (t : serreTargetIndex C) :
    serreTargetCover C L hL t ≤ lineInverseCover L hL t.2.2 := inf_le_right

theorem serreTargetCover_covers : (⨆ t, serreTargetCover C L hL t) = ⊤ := by
  apply top_unique
  intro x hx
  have hxj : x ∈ ⨆ j, conormalCover C j := by
    rw [C.regularImmersion.cover]
    trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hxj
  have hxa : C.embedding x ∈ ⨆ a, stdOpen (𝓞 K) C.dimension a := by
    rw [iSup_stdOpen]
    trivial
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hxa
  exact Opens.mem_iSup.mpr ⟨(j, a, x), ⟨hj, ha⟩, (hL x).choose_spec.1⟩

/-- Normal coordinates are the original inverse-determinant chart coordinates. -/
def serreTargetNormalCoordinates (t : serreTargetIndex C) :
    ModuleTrivialOn (arithmeticNormalDeterminant C) (serreTargetCover C L hL t) :=
  (serreChartCoordinates
    (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) t.1).mono
      (serreTargetCover_le_normal C L hL t)

/-- The actual standard canonical frame pulled back along the fixed embedding. -/
def serreTargetAmbientFrame (a : Fin (C.dimension + 1)) :
    (arithmeticAmbientCanonical C).restrict
        (C.embedding ⁻¹ᵁ stdOpen (𝓞 K) C.dimension a).ι ≅
      SheafOfModules.unit
        (C.embedding ⁻¹ᵁ stdOpen (𝓞 K) C.dimension a).toScheme.ringCatSheaf :=
  pullbackLocalFrame C.embedding (omegaPN (𝓞 K) C.dimension)
    (stdOpen (𝓞 K) C.dimension a)
    (PNTwist_restrict (𝓞 K) C.dimension (-((C.dimension : ℤ) + 1)) a)

/-- Ambient coordinates come from the actual pullback of the original omega frame. -/
def serreTargetAmbientCoordinates (t : serreTargetIndex C) :
    ModuleTrivialOn (arithmeticAmbientCanonical C) (serreTargetCover C L hL t) :=
  (lineCoordinatesOfRestrictionIso (serreTargetAmbientFrame C t.2.1)).mono
    (serreTargetCover_le_omega C L hL t)

/-- The inverse-line coordinates are those of the original reverse line cocycle. -/
def serreTargetInverseCoordinates (t : serreTargetIndex C) :
    ModuleTrivialOn (lineInverse L hL) (serreTargetCover C L hL t) :=
  (serreChartCoordinates (inverseLineFrameCocycle (lineInverseCover L hL)
    (lineInverseOriginalCoordinates L hL)) t.2.2).mono
      (serreTargetCover_le_inverse C L hL t)

/-- The cocycle is computed from the three actual geometric factors and keeps
the grouping of `arithmeticSerreTarget`. -/
def serreTargetCocycle : ChartCocycle (serreTargetCover C L hL) :=
  productChartCocycle
    (productChartCocycle
      (lineFrameCocycle (serreTargetCover C L hL) (serreTargetNormalCoordinates C L hL))
      (lineFrameCocycle (serreTargetCover C L hL) (serreTargetAmbientCoordinates C L hL)))
    (lineFrameCocycle (serreTargetCover C L hL) (serreTargetInverseCoordinates C L hL))

/-- The independent geometric target is genuinely isomorphic to its chart
representation, using the actual tensor product twice. -/
def serreTargetChartIso :
    arithmeticSerreTarget C L hL ≅
      chartModule (serreTargetCover C L hL) (serreTargetCocycle C L hL) := by
  let U := serreTargetCover C L hL
  let A := serreTargetNormalCoordinates C L hL
  let B := serreTargetAmbientCoordinates C L hL
  let D := serreTargetInverseCoordinates C L hL
  let hU := serreTargetCover_covers C L hL
  let e : omegaAdj C ≅ chartModule U
      (productChartCocycle (lineFrameCocycle U A) (lineFrameCocycle U B)) :=
    sheafTensorIso (lineFrameIso U A hU).symm (lineFrameIso U B hU).symm ≪≫
      chartTensorIso (fun _ _ => rfl) hU
  exact sheafTensorIso e (lineFrameIso U D hU).symm ≪≫
    chartTensorIso (fun _ _ => rfl) hU

/-- Genuine scalar coordinates on the actual target sections. -/
def serreTargetCoordinates (t : serreTargetIndex C) :
    ModuleTrivialOn (arithmeticSerreTarget C L hL) (serreTargetCover C L hL t) where
  e W hW :=
    (((SheafOfModules.evaluation C.X.ringCatSheaf (op W)).mapIso
      (serreTargetChartIso C L hL)) ≪≫
        (chartSections (serreTargetCocycle C L hL) t hW).toModuleIso).toLinearEquiv
  res W W' hW h s := by
    change chartSections (serreTargetCocycle C L hL) t (h.trans hW)
        ((serreTargetChartIso C L hL).hom.app W'
          ((arithmeticSerreTarget C L hL).presheaf.map (homOfLE h).op s)) = _
    rw [serreModuleHom_restrict (X := C.X) (serreTargetChartIso C L hL).hom]
    exact chartSections_res (serreTargetCocycle C L hL) t hW h
      ((serreTargetChartIso C L hL).hom.app W s)

/-- The actual target-coordinate transition on every common source subopen. -/
theorem serreTargetCoordinates_transition (t u : serreTargetIndex C)
    (W : C.X.Opens) (ht : W ≤ serreTargetCover C L hL t)
    (hu : W ≤ serreTargetCover C L hL u)
    (s : Γ(arithmeticSerreTarget C L hL, W)) :
    (serreTargetCoordinates C L hL t).e W ht s =
      resO (le_inf ht hu) ((serreTargetCocycle C L hL).transition t u) *
        (serreTargetCoordinates C L hL u).e W hu s :=
  chartSections_transition (serreTargetCocycle C L hL) t u (le_inf ht hu)
    ((serreTargetChartIso C L hL).hom.app W s)

/-- The normal factor is literally the determinant of the reversed original
conormal frame change on the common source open. -/
theorem serreTargetNormalCoordinates_transition (t u : serreTargetIndex C)
    (W : C.X.Opens) (ht : W ≤ serreTargetCover C L hL t)
    (hu : W ≤ serreTargetCover C L hL u) :
    lineTransition (serreTargetNormalCoordinates C L hL t)
        (serreTargetNormalCoordinates C L hL u) W ht hu =
      (frameTransitionMatrix (conormalCover C) (conormalCoordinates C)
        u.1 t.1 W (hu.trans (serreTargetCover_le_normal C L hL u))
          (ht.trans (serreTargetCover_le_normal C L hL t))).det := by
  rw [serreTargetNormalCoordinates, serreTargetNormalCoordinates,
    serreChartCoordinates_transition]
  exact frameTransitionDet_res (conormalCover C) (conormalCoordinates C)
    u.1 t.1 _ W inf_le_right inf_le_left _

/-- The inverse-line factor is literally the reverse transition of the
original supplied L frames on the common source open. -/
theorem serreTargetInverseCoordinates_transition (t u : serreTargetIndex C)
    (W : C.X.Opens) (ht : W ≤ serreTargetCover C L hL t)
    (hu : W ≤ serreTargetCover C L hL u) :
    lineTransition (serreTargetInverseCoordinates C L hL t)
        (serreTargetInverseCoordinates C L hL u) W ht hu =
      lineTransition (lineInverseOriginalCoordinates L hL u.2.2)
        (lineInverseOriginalCoordinates L hL t.2.2) W
        (hu.trans (serreTargetCover_le_inverse C L hL u))
        (ht.trans (serreTargetCover_le_inverse C L hL t)) := by
  rw [serreTargetInverseCoordinates, serreTargetInverseCoordinates,
    serreChartCoordinates_transition]
  exact lineTransition_res (lineInverseOriginalCoordinates L hL u.2.2)
    (lineInverseOriginalCoordinates L hL t.2.2) _ W inf_le_right inf_le_left _

end ArithCoh.SerreLambda
