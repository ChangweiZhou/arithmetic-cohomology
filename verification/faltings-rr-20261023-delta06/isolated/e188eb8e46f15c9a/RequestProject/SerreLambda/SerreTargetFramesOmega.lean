module

public import RequestProject.SerreLambda.SerreTargetFrames
public import RequestProject.SerreLambda.SerreTargetFramesNormalization

/-! The ambient factor of the independent target has the original canonical
coefficient, through the actual embedding pullback and its literal unit. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.Geom ArithCoh.Projective

attribute [local irreducible] lineCoordinatesOfRestrictionIso

section CoordinateConsumers
variable {X : Scheme.{0}}

/-- Remove only the explicit restriction adapter, keeping the original
coordinate structures opaque. -/
theorem serreLineTransition_mono {F : X.Modules} {U V U' V' : X.Opens}
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn F V)
    (hU : U' ≤ U) (hV : V' ≤ V) (W : X.Opens)
    (hW : W ≤ U') (hW' : W ≤ V') :
    lineTransition (A.mono hU) (B.mono hV) W hW hW' =
      lineTransition A B W (hW.trans hU) (hW'.trans hV) := rfl

/-- Evaluate the fixed grouped product cocycle before substituting concrete
geometric factors. -/
theorem serreProductFrameCocycle_transition {ι : Type} (U : ι → X.Opens)
    {F G H : X.Modules} (A : ∀ i, ModuleTrivialOn F (U i))
    (B : ∀ i, ModuleTrivialOn G (U i)) (D : ∀ i, ModuleTrivialOn H (U i))
    (t u : ι) (W : X.Opens) (ht : W ≤ U t) (hu : W ≤ U u) :
    resO (le_inf ht hu)
      ((productChartCocycle
        (productChartCocycle (lineFrameCocycle U A) (lineFrameCocycle U B))
        (lineFrameCocycle U D)).transition t u) =
      (lineTransition (A t) (A u) W ht hu * lineTransition (B t) (B u) W ht hu) *
        lineTransition (D t) (D u) W ht hu := by
  change resO (le_inf ht hu)
    ((lineTransition (A t) (A u) _ inf_le_left inf_le_right *
      lineTransition (B t) (B u) _ inf_le_left inf_le_right) *
      lineTransition (D t) (D u) _ inf_le_left inf_le_right) = _
  rw [map_mul, map_mul, lineTransition_res, lineTransition_res, lineTransition_res]

end CoordinateConsumers

section PullbackSections
variable {X Y : Scheme.{0}} (f : X ⟶ Y) (F : Y.Modules)

/-- The actual adjunction unit, with its codomain presented as the original
pullback sections so that their source-ring scalar action is explicit. -/
def serrePullbackSection (V : Y.Opens) :
    Γ(F, V) →+ Γ((Scheme.Modules.pullback f).obj F, f ⁻¹ᵁ V) :=
  (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app V).hom

theorem serrePullbackSection_res {U V : Y.Opens} (h : V ≤ U) (s : Γ(F, U)) :
    serrePullbackSection f F V (F.presheaf.map (homOfLE h).op s) =
      ((Scheme.Modules.pullback f).obj F).presheaf.map
        (homOfLE (f.preimage_mono h)).op (serrePullbackSection f F U s) :=
  PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).val (homOfLE h).op s

theorem serrePullbackSection_smul (V : Y.Opens) (r : Γ(Y, V)) (s : Γ(F, V)) :
    serrePullbackSection f F V (r • s) =
      (f.app V r) • serrePullbackSection f F V s :=
  (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).val.app (op V)).hom.map_smul r s

/-- Convert the checked unit-generator theorem to the explicit pullback
section carrier while its sheaf and frame are still abstract. -/
theorem serrePullbackLineCoordinates_generator_typed (U : Y.Opens)
    (t : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (s : Γ(F, U))
    (hs : t.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (1 : Γ(U.toScheme, ⊤))) :
    (lineCoordinatesOfRestrictionIso (pullbackLocalFrame f F U t)).e
      (f ⁻¹ᵁ U) le_rfl (serrePullbackSection f F U s) = 1 :=
  serrePullbackLineCoordinates_generator (X := X) (Y := Y) f F U t s hs

/-- Restrict a previously normalized generator before substituting concrete
coordinates or chart modules. -/
theorem serrePullbackGenerator_restrict {U : Y.Opens}
    (A : ModuleTrivialOn ((Scheme.Modules.pullback f).obj F) (f ⁻¹ᵁ U))
    (s : Γ(F, U)) (hs : A.e (f ⁻¹ᵁ U) le_rfl (serrePullbackSection f F U s) = 1)
    {V : Y.Opens} (h : V ≤ U) :
    A.e (f ⁻¹ᵁ V) (f.preimage_mono h)
      (serrePullbackSection f F V (F.presheaf.map (homOfLE h).op s)) = 1 := by
  rw [serrePullbackSection_res,
    A.res (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) le_rfl (f.preimage_mono h), hs, map_one]

/-- The source-ring coefficient of two genuinely normalized pullback
generators, proved with abstract sheaves and explicit section carriers. -/
theorem serrePullbackTransition_of_generators {U U' V : Y.Opens}
    (A : ModuleTrivialOn ((Scheme.Modules.pullback f).obj F) (f ⁻¹ᵁ U))
    (B : ModuleTrivialOn ((Scheme.Modules.pullback f).obj F) (f ⁻¹ᵁ U'))
    (ha : V ≤ U) (hb : V ≤ U')
    (ea eb : Γ(F, V) ≃ₗ[Γ(Y, V)] Γ(Y, V))
    (hsa : A.e (f ⁻¹ᵁ V) (f.preimage_mono ha)
      (serrePullbackSection f F V (ea.symm 1)) = 1)
    (hsb : B.e (f ⁻¹ᵁ V) (f.preimage_mono hb)
      (serrePullbackSection f F V (eb.symm 1)) = 1) :
    lineTransition A B (f ⁻¹ᵁ V) (f.preimage_mono ha) (f.preimage_mono hb) =
      f.app V (ea (eb.symm 1)) := by
  have hbunit : (B.e (f ⁻¹ᵁ V) (f.preimage_mono hb)).symm 1 =
      serrePullbackSection f F V (eb.symm 1) := by
    apply (B.e (f ⁻¹ᵁ V) (f.preimage_mono hb)).injective
    rw [LinearEquiv.apply_symm_apply, hsb]
  have hs : eb.symm 1 = ea (eb.symm 1) • ea.symm 1 := by
    apply ea.injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  change A.e (f ⁻¹ᵁ V) (f.preimage_mono ha)
      ((B.e (f ⁻¹ᵁ V) (f.preimage_mono hb)).symm 1) = _
  rw [hbunit]
  have hp := congrArg (serrePullbackSection f F V) hs
  rw [serrePullbackSection_smul] at hp
  calc
    _ = A.e (f ⁻¹ᵁ V) (f.preimage_mono ha)
        ((f.app V (ea (eb.symm 1))) • serrePullbackSection f F V (ea.symm 1)) :=
      congrArg (A.e (f ⁻¹ᵁ V) (f.preimage_mono ha)) hp
    _ = _ := by rw [map_smul, hsa, smul_eq_mul, mul_one]

end PullbackSections

section PullbackChart
variable {X Y : Scheme.{0}} (f : X ⟶ Y) {ι : Type} {U : ι → Y.Opens}
    (g : ChartCocycle U)

/-- The original chart generator is sent literally to one by its restriction frame. -/
theorem serreChartRestrictIso_generator (a : ι) :
    (chartRestrictIso g a).hom.app ⊤
        ((chartModule U g).presheaf.map (eqToHom (U a).ι_image_top).op
          ((chartSections g a le_rfl).symm 1)) =
      (1 : Γ((U a).toScheme, ⊤)) := by
  change ((U a).ι.appIso ⊤).hom
    (chartSections g a ((U a).ι_image_le ⊤)
      (chartRes (U a).ι_image_top.le ((chartSections g a le_rfl).symm 1))) = 1
  rw [chartSections_res g a (le_refl (U a)) (U a).ι_image_top.le,
    LinearEquiv.apply_symm_apply, map_one, map_one]

/-- A closed application of the literal pullback-generator normalization.
Its inferred result preserves the section carriers selected by that theorem. -/
def serrePullbackChartFullGenerator_proof (a : ι) :=
  serrePullbackLineCoordinates_generator_typed (X := X) (Y := Y) f (chartModule U g) (U a)
    (chartRestrictIso g a) ((chartSections g a (le_refl (U a))).symm 1)
    (serreChartRestrictIso_generator g a)

/-- Pullback of the original chart generator, on every ambient refinement,
has coordinate one in the fixed actual pullback frame. -/
theorem serrePullbackChartCoordinates_generator (a : ι) {V : Y.Opens}
    (ha : V ≤ U a) :
    (lineCoordinatesOfRestrictionIso
        (pullbackLocalFrame f (chartModule U g) (U a) (chartRestrictIso g a))).e
      (f ⁻¹ᵁ V) (f.preimage_mono ha)
      (serrePullbackSection f (chartModule U g) V ((chartSections g a ha).symm 1)) = 1 := by
  let s := (chartSections g a le_rfl).symm (1 : Γ(Y, U a))
  have hres : (chartModule U g).presheaf.map (homOfLE ha).op s =
      (chartSections g a ha).symm 1 := by
    simpa only [map_one] using ModuleTrivialOn.symm_res
      (serreChartCoordinates g a) (U a) V le_rfl ha (1 : Γ(Y, U a))
  have hgen := serrePullbackGenerator_restrict (X := X) (Y := Y) (U := U a) (V := V)
    f (chartModule U g)
    (lineCoordinatesOfRestrictionIso
      (pullbackLocalFrame f (chartModule U g) (U a) (chartRestrictIso g a)))
    s (serrePullbackChartFullGenerator_proof (X := X) (Y := Y) f g a) ha
  rw [hres] at hgen
  exact hgen

/-- Actual pullback-coordinate transition on an ambient common subopen.
No transition datum is supplied: it is the original chart coefficient. -/
theorem serrePullbackChartCoordinates_transition (a b : ι) {V : Y.Opens}
    (ha : V ≤ U a) (hb : V ≤ U b) :
    lineTransition
        (lineCoordinatesOfRestrictionIso
          (pullbackLocalFrame f (chartModule U g) (U a) (chartRestrictIso g a)))
        (lineCoordinatesOfRestrictionIso
          (pullbackLocalFrame f (chartModule U g) (U b) (chartRestrictIso g b)))
        (f ⁻¹ᵁ V) (f.preimage_mono ha) (f.preimage_mono hb) =
      f.app V (chartSections g a ha ((chartSections g b hb).symm 1)) := by
  have hresult := serrePullbackTransition_of_generators (X := X) (Y := Y)
    (U := U a) (U' := U b) (V := V)
    f (chartModule U g)
    (lineCoordinatesOfRestrictionIso
      (pullbackLocalFrame f (chartModule U g) (U a) (chartRestrictIso g a)))
    (lineCoordinatesOfRestrictionIso
      (pullbackLocalFrame f (chartModule U g) (U b) (chartRestrictIso g b))) ha hb
    (chartSections g a ha) (chartSections g b hb)
    (serrePullbackChartCoordinates_generator (X := X) (Y := Y) (U := U) f g a ha)
    (serrePullbackChartCoordinates_generator (X := X) (Y := Y) (U := U) f g b hb)
  exact hresult

end PullbackChart

variable {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)

/-- The fixed ambient target frames have the literal omega coefficient under
the actual structure-sheaf map of the embedding. This applies, in particular,
to every original affine refinement used by the Ext-coordinate comparison. -/
theorem serreTargetAmbientFrame_transition (a b : Fin (C.dimension + 1))
    (V : (space (𝓞 K) C.dimension).Opens)
    (ha : V ≤ stdOpen (𝓞 K) C.dimension a)
    (hb : V ≤ stdOpen (𝓞 K) C.dimension b) :
    lineTransition
      (lineCoordinatesOfRestrictionIso (serreTargetAmbientFrame C a))
      (lineCoordinatesOfRestrictionIso (serreTargetAmbientFrame C b))
      (C.embedding ⁻¹ᵁ V) (C.embedding.preimage_mono ha) (C.embedding.preimage_mono hb) =
        C.embedding.app V (omegaCoefficientTransition (𝓞 K) C.dimension V a b ha hb) :=
  serrePullbackChartCoordinates_transition (X := C.X) (Y := space (𝓞 K) C.dimension)
    C.embedding
    (coordinatePowerCocycle (𝓞 K) C.dimension (-((C.dimension : ℤ) + 1))) a b ha hb

variable (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The original ambient common open for a pair of fixed target frames. -/
def serreTargetAmbientOverlap (t u : serreTargetIndex C) :
    (space (𝓞 K) C.dimension).Opens :=
  stdOpen (𝓞 K) C.dimension t.2.1 ⊓ stdOpen (𝓞 K) C.dimension u.2.1

theorem serreTargetCommon_le_ambient (t u : serreTargetIndex C)
    (W : C.X.Opens) (ht : W ≤ serreTargetCover C L hL t)
    (hu : W ≤ serreTargetCover C L hL u) :
    W ≤ C.embedding ⁻¹ᵁ serreTargetAmbientOverlap C t u :=
  fun _ h => ⟨(ht h).1.2, (hu h).1.2⟩

/-- The actual original omega coefficient, pulled back by the embedding and
restricted to the common source open. -/
def serreTargetOmegaCoefficient (t u : serreTargetIndex C)
    (W : C.X.Opens) (ht : W ≤ serreTargetCover C L hL t)
    (hu : W ≤ serreTargetCover C L hL u) : Γ(C.X, W) :=
  resO (serreTargetCommon_le_ambient C L hL t u W ht hu)
    (C.embedding.app (serreTargetAmbientOverlap C t u)
      (omegaCoefficientTransition (𝓞 K) C.dimension (serreTargetAmbientOverlap C t u)
        t.2.1 u.2.1 inf_le_left inf_le_right))

/-- Ambient coordinates on the actual common cover retain that literal
original omega coefficient. -/
theorem serreTargetAmbientCoordinates_transition (t u : serreTargetIndex C)
    (W : C.X.Opens) (ht : W ≤ serreTargetCover C L hL t)
    (hu : W ≤ serreTargetCover C L hL u) :
    lineTransition (serreTargetAmbientCoordinates C L hL t)
        (serreTargetAmbientCoordinates C L hL u) W ht hu =
      serreTargetOmegaCoefficient C L hL t u W ht hu := by
  have h := lineTransition_res
    (lineCoordinatesOfRestrictionIso (serreTargetAmbientFrame C t.2.1))
    (lineCoordinatesOfRestrictionIso (serreTargetAmbientFrame C u.2.1))
    (C.embedding ⁻¹ᵁ serreTargetAmbientOverlap C t u) W
    (C.embedding.preimage_mono inf_le_left) (C.embedding.preimage_mono inf_le_right)
    (serreTargetCommon_le_ambient C L hL t u W ht hu)
  rw [serreTargetAmbientFrame_transition] at h
  rw [serreTargetAmbientCoordinates, serreTargetAmbientCoordinates,
    serreLineTransition_mono]
  exact h.symm

/-- The explicit geometric transition of the independent target. Its three
factors are the reversed original conormal determinant, original omega
coefficient, and reversed original L coordinate change. -/
def serreTargetTransitionScalar (t u : serreTargetIndex C)
    (W : C.X.Opens) (ht : W ≤ serreTargetCover C L hL t)
    (hu : W ≤ serreTargetCover C L hL u) : Γ(C.X, W) :=
  ((frameTransitionMatrix (conormalCover C) (conormalCoordinates C)
      u.1 t.1 W (hu.trans (serreTargetCover_le_normal C L hL u))
        (ht.trans (serreTargetCover_le_normal C L hL t))).det *
    serreTargetOmegaCoefficient C L hL t u W ht hu) *
    lineTransition (lineInverseOriginalCoordinates L hL u.2.2)
      (lineInverseOriginalCoordinates L hL t.2.2) W
      (hu.trans (serreTargetCover_le_inverse C L hL u))
      (ht.trans (serreTargetCover_le_inverse C L hL t))

/-- The cocycle of the actual tensor representation equals the original
geometric three-factor expression, without any transition hypothesis. -/
theorem serreTargetCocycle_transition (t u : serreTargetIndex C)
    (W : C.X.Opens) (ht : W ≤ serreTargetCover C L hL t)
    (hu : W ≤ serreTargetCover C L hL u) :
    resO (le_inf ht hu) ((serreTargetCocycle C L hL).transition t u) =
      serreTargetTransitionScalar C L hL t u W ht hu := by
  rw [serreTargetCocycle,
    serreProductFrameCocycle_transition (X := C.X) (serreTargetCover C L hL),
    serreTargetNormalCoordinates_transition, serreTargetAmbientCoordinates_transition,
    serreTargetInverseCoordinates_transition]
  rfl

/-- Actual sections of the independent target change coordinates by the
original inverse determinant, canonical coefficient, and inverse L transition. -/
theorem serreTargetCoordinates_geometric_transition (t u : serreTargetIndex C)
    (W : C.X.Opens) (ht : W ≤ serreTargetCover C L hL t)
    (hu : W ≤ serreTargetCover C L hL u)
    (s : Γ(arithmeticSerreTarget C L hL, W)) :
    (serreTargetCoordinates C L hL t).e W ht s =
      serreTargetTransitionScalar C L hL t u W ht hu *
        (serreTargetCoordinates C L hL u).e W hu s := by
  rw [serreTargetCoordinates_transition C L hL t u W ht hu s,
    serreTargetCocycle_transition]

/-- On the actual ambient refinements used by the affine Ext coordinates,
the canonical factor is the literal structure-sheaf image on that same open. -/
theorem serreTargetCoordinates_transition_on_preimage (t u : serreTargetIndex C)
    (V : (space (𝓞 K) C.dimension).Opens)
    (ha : V ≤ stdOpen (𝓞 K) C.dimension t.2.1)
    (hb : V ≤ stdOpen (𝓞 K) C.dimension u.2.1)
    (ht : C.embedding ⁻¹ᵁ V ≤ serreTargetCover C L hL t)
    (hu : C.embedding ⁻¹ᵁ V ≤ serreTargetCover C L hL u)
    (s : Γ(arithmeticSerreTarget C L hL, C.embedding ⁻¹ᵁ V)) :
    (serreTargetCoordinates C L hL t).e (C.embedding ⁻¹ᵁ V) ht s =
      (((frameTransitionMatrix (conormalCover C) (conormalCoordinates C)
          u.1 t.1 (C.embedding ⁻¹ᵁ V)
          (hu.trans (serreTargetCover_le_normal C L hL u))
          (ht.trans (serreTargetCover_le_normal C L hL t))).det *
        C.embedding.app V
          (omegaCoefficientTransition (𝓞 K) C.dimension V t.2.1 u.2.1 ha hb)) *
        lineTransition (lineInverseOriginalCoordinates L hL u.2.2)
          (lineInverseOriginalCoordinates L hL t.2.2) (C.embedding ⁻¹ᵁ V)
          (hu.trans (serreTargetCover_le_inverse C L hL u))
          (ht.trans (serreTargetCover_le_inverse C L hL t))) *
      (serreTargetCoordinates C L hL u).e (C.embedding ⁻¹ᵁ V) hu s := by
  have hω : lineTransition (serreTargetAmbientCoordinates C L hL t)
        (serreTargetAmbientCoordinates C L hL u) (C.embedding ⁻¹ᵁ V) ht hu =
      C.embedding.app V
        (omegaCoefficientTransition (𝓞 K) C.dimension V t.2.1 u.2.1 ha hb) := by
    rw [serreTargetAmbientCoordinates, serreTargetAmbientCoordinates,
      serreLineTransition_mono]
    exact serreTargetAmbientFrame_transition C t.2.1 u.2.1 V ha hb
  rw [serreTargetCoordinates_transition C L hL t u (C.embedding ⁻¹ᵁ V) ht hu s]
  rw [serreTargetCocycle,
    serreProductFrameCocycle_transition (X := C.X) (serreTargetCover C L hL)
      (serreTargetNormalCoordinates C L hL) (serreTargetAmbientCoordinates C L hL)
      (serreTargetInverseCoordinates C L hL) t u (C.embedding ⁻¹ᵁ V) ht hu,
    serreTargetNormalCoordinates_transition, hω, serreTargetInverseCoordinates_transition]

end ArithCoh.SerreLambda
