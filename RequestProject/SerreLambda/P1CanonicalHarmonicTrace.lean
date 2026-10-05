module

public import RequestProject.SerreLambda.P1AugmentationTotalIdentification
public import RequestProject.SerreLambda.P1CanonicalAugmentationNormalization
public import RequestProject.SerreLambda.P1HarmonicModelCoordinates
public import RequestProject.SerreLambda.FiniteModelShiftedDualNaturalityAlong
public import RequestProject.SerreLambda.P1FiniteTraceExtraction

/-! The final concrete P¹ trace comparison in the original harmonic
coordinates. The maps below are actual Čech/Laurent maps of the original
source and target models; no finite trace square is supplied as input. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre
open ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.SerreLambda

theorem p1ZeroEmbedding :
    ComplexShape.embeddingUpIntGE 0 = ComplexShape.embeddingUpNat := by
  unfold ComplexShape.embeddingUpIntGE ComplexShape.embeddingUpNat ComplexShape.Embedding.mk'
  congr 1
  funext q
  exact zero_add (q : ℤ)

/-- Translation by zero keeps the actual original extension coordinates. -/
def p1ZeroTranslationIso {R : Type} [CommRing R] (D : CochainComplex (ModuleCat R) ℕ) :
    D.extend (ComplexShape.embeddingUpIntGE 0) ≅ D.extend ComplexShape.embeddingUpNat :=
  eqToIso (congrArg (fun e => D.extend e) p1ZeroEmbedding)

private theorem p1ExtendTransport_map {R : Type} [CommRing R]
    {D E : CochainComplex (ModuleCat R) ℕ}
    (e e' : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ)) (he : e = e') (f : D ⟶ E) :
    HomologicalComplex.extendMap f e ≫ (eqToIso (congrArg (fun a => E.extend a) he)).hom =
      (eqToIso (congrArg (fun a => D.extend a) he)).hom ≫ HomologicalComplex.extendMap f e' := by
  subst e'
  simp

/-- Actual maps commute with the zero-translation adapter. -/
theorem p1ZeroTranslationIso_naturality {R : Type} [CommRing R]
    {D E : CochainComplex (ModuleCat R) ℕ} (f : D ⟶ E) :
    HomologicalComplex.extendMap f (ComplexShape.embeddingUpIntGE 0) ≫
      (p1ZeroTranslationIso E).hom =
      (p1ZeroTranslationIso D).hom ≫ HomologicalComplex.extendMap f ComplexShape.embeddingUpNat :=
  p1ExtendTransport_map _ _ p1ZeroEmbedding f

private theorem p1ExtendTransport_coordinates {R : Type} [CommRing R]
    (D : CochainComplex (ModuleCat R) ℕ)
    (e e' : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ)) (he : e = e')
    (q : ℕ) (k : ℤ) (hq : e.f q = k) (hq' : e'.f q = k) :
    (eqToIso (congrArg (fun a => D.extend a) he)).hom.f k ≫
      (D.extendXIso e' hq').hom = (D.extendXIso e hq).hom := by
  subst e'
  simp

/-- The inverse original finite coordinate also commutes with translation by zero. -/
theorem p1ZeroTranslationIso_inv_coordinates {R : Type} [CommRing R]
    (D : CochainComplex (ModuleCat R) ℕ) (q : ℕ) :
    (D.extendXIso (ComplexShape.embeddingUpIntGE 0) (i := q) (by simp)).inv ≫
      (p1ZeroTranslationIso D).hom.f (q : ℤ) =
      (D.extendXIso ComplexShape.embeddingUpNat (i := q) rfl).inv := by
  apply (cancel_mono (D.extendXIso ComplexShape.embeddingUpNat (i := q) rfl).hom).mp
  dsimp only [p1ZeroTranslationIso]
  rw [Category.assoc, p1ExtendTransport_coordinates D _ _ p1ZeroEmbedding q q
    (by simp) rfl, Iso.inv_hom_id, Iso.inv_hom_id]

/-- Actual sheaf maps commute with the original natural-degree extension
coordinate used by the Laurent equivalence. -/
theorem p1CechZMap_coordinates {R : Type} [CommRing R]
    {F G : (space R 1).Modules} (f : F ⟶ G) (q : ℕ)
    (z : ((serreSheafCechFunctorZ R 1).obj F).X (q : ℤ)) :
    s3bResolvedCoordinates R 1 G q q rfl
      ((((serreSheafCechFunctorZ R 1).map f).f q).hom z) =
      moduleCechLinearMap f q (s3bResolvedCoordinates R 1 F q q rfl z) := by
  exact congrArg (fun g => g.hom z)
    (SerreCechTotalCoordinates.extendMap_f_hom ((serreSheafCechFunctor R 1).map f) q)

/-- The original shifted-dual trace, read pointwise after its actual
source and target maps. This is only the literal composition-application law. -/
private theorem p1FiniteTrace_pointwise {R : Type} [CommRing R]
    {A B E F X Y : CochainComplex (ModuleCat R) ℤ}
    (a : A ⟶ B) (r : B ⟶ E) (l : E ⟶ F)
    (t : F ⟶ dualCx X (1 : ℤ)) (c : Y ⟶ X)
    (k : ℤ) (y : A.X k) (x : Y.X (1 - k)) :
    (((a ≫ r ≫ l ≫ (t ≫ dualCxMap (N := (1 : ℤ)) c)).f k).hom y) x =
      ((t.f k).hom (((r ≫ l).f k).hom ((a.f k).hom y))) ((c.f (1 - k)).hom x) := by
  rfl

/-- The same literal pointwise readback for the original Laurent trace. -/
private theorem p1LaurentTrace_pointwise {R : Type} [CommRing R]
    {A B X Y : CochainComplex (ModuleCat R) ℤ} (n : ℤ)
    (a : A ⟶ B) (b : B ⟶ (laurentCx R 1 (-n - 2)).complex)
    (c : Y ⟶ X) (e : X ⟶ (laurentCx R 1 n).complex)
    (k : ℤ) (y : A.X k) (x : Y.X (1 - k)) :
    (((a ≫ b ≫ laurentTraceMap R 1 n (-n - 2) ≫
      dualCxMap (N := (1 : ℤ)) (c ≫ e)).f k).hom y) x =
      laurentPairing (1 - k).toNat
        (((e.f (1 - k)).hom ((c.f (1 - k)).hom x))).val
        (((b.f k).hom ((a.f k).hom y))).val := by
  rfl

variable (K : Type) [Field K] [NumberField K] (n : ℤ)
  (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

local notation "C" => p1SerreLCICurve K
local notation "L" => PNTwist (𝓞 K) 1 n
local notation "T" => arithmeticSerreTarget C L hL
local notation "M" => commonCechFiniteModel (ArithCoh.RelativeCanonical.LCIProjectiveFlatRelativeCurve.toProjectiveFlatRelativeCurve C) L hL
local notation "N" => arithmeticSerreTargetFiniteModel C L hL

/-- The original source model in actual Laurent coordinates. -/
def p1SourceLaurentCoordinates :
    finiteProjectiveModelComplex M ⟶ (laurentCx (𝓞 K) 1 n).complex :=
  commonCechModelToFullZ (C).toProjectiveFlatRelativeCurve L M ≫
    (serreSheafCechFunctorZ (𝓞 K) 1).map
      ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).hom.app L) ≫
    (twistLaurentCechIso (𝓞 K) 1 n).inv

/-- The original target model in its independently normalized complementary
Laurent twist. The Serre trace is not used to define this map. -/
def p1TargetLaurentCoordinates :
    finiteProjectiveModelComplex N ⟶ (laurentCx (𝓞 K) 1 (-n - 2)).complex :=
  commonCechModelToFullZ (C).toProjectiveFlatRelativeCurve T N ≫
    (serreSheafCechFunctorZ (𝓞 K) 1).map
      (((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).app T ≪≫
        p1SerreTargetTwistIso K n hL).hom) ≫
    (twistLaurentCechIso (𝓞 K) 1 (-n - 2)).inv

/-- Original target Čech cochains, without a finite model, in the same
actual complementary Laurent coordinates. -/
def p1TargetCechLaurentCoordinates :
    arithmeticSerreTranslatedCech C L hL ⟶ (laurentCx (𝓞 K) 1 (-n - 2)).complex :=
  (p1ZeroTranslationIso ((serreSheafCechFunctor (𝓞 K) 1).obj
    ((Scheme.Modules.pushforward (C).embedding).obj T))).hom ≫
    (serreSheafCechFunctorZ (𝓞 K) 1).map
      (((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).app T ≪≫
        p1SerreTargetTwistIso K n hL).hom) ≫
    (twistLaurentCechIso (𝓞 K) 1 (-n - 2)).inv

/-- The actual source S3B augmentation followed by its original Laurent
coordinates, with no choice of a comparison map to the twist. -/
def p1SourceAugmentationLaurent :
    s3bTotalCech (𝓞 K) 1 (arithmeticSerrePushforward (C).toProjectiveFlatRelativeCurve L hL)
      (by decide) ⟶ (laurentCx (𝓞 K) 1 n).complex :=
  s3bAugmentation (𝓞 K) 1 (arithmeticSerrePushforward (C).toProjectiveFlatRelativeCurve L hL)
    (by decide) ≫
    (serreSheafCechFunctorZ (𝓞 K) 1).map
      ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).hom.app L) ≫
    (twistLaurentCechIso (𝓞 K) 1 n).inv

/-- The actual source-lift triangle remains its original homotopy in
Laurent coordinates. It removes the remaining source-lift choice. -/
theorem p1SourceComparison_laurent_homotopy :
    Nonempty (Homotopy
      (arithmeticS3BComparison (C).toProjectiveFlatRelativeCurve L hL (by change (0 : ℕ) < 1; decide) ≫
        p1SourceAugmentationLaurent K n hL)
      (p1SourceLaurentCoordinates K n hL)) := by
  have H := (arithmeticS3BComparison_homotopy (C).toProjectiveFlatRelativeCurve L hL
    (by change (0 : ℕ) < 1; decide)).compRight
    ((serreSheafCechFunctorZ (𝓞 K) 1).map
      ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).hom.app L) ≫
      (twistLaurentCechIso (𝓞 K) 1 n).inv)
  exact ⟨by simpa only [p1SourceAugmentationLaurent, p1SourceLaurentCoordinates,
    arithmeticCommonModelToCech, Category.assoc] using H⟩

/-- The original target model augmentation commutes with its actual
zero-translation and Laurent coordinate maps. -/
theorem p1TargetModel_laurent_coordinates :
    arithmeticSerreTranslatedModelToCech C L hL ≫ p1TargetCechLaurentCoordinates K n hL =
      (p1ZeroTranslationIso (twoTermCochain (N).d)).hom ≫ p1TargetLaurentCoordinates K n hL := by
  have h := p1ZeroTranslationIso_naturality
    (commonCechModelToFull (C).toProjectiveFlatRelativeCurve T N)
  simpa only [arithmeticSerreTranslatedModelToCech, p1TargetCechLaurentCoordinates,
    p1TargetLaurentCoordinates, commonCechModelToFullZ, Category.assoc] using
    congrArg (fun f :
      (twoTermCochain (N).d).extend (ComplexShape.embeddingUpIntGE 0) ⟶
        ((serreSheafCechFunctor (𝓞 K) 1).obj
          ((Scheme.Modules.pushforward (C).embedding).obj T)).extend ComplexShape.embeddingUpNat =>
      f ≫ (serreSheafCechFunctorZ (𝓞 K) 1).map
      (((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).app T ≪≫
        p1SerreTargetTwistIso K n hL).hom) ≫
        (twistLaurentCechIso (𝓞 K) 1 (-n - 2)).inv) h

/-- The target Laurent coordinate reads exactly the original GE0 Čech
extension coordinate and the independently fixed target-twist map. -/
theorem p1TargetCechLaurentCoordinates_coefficient (q : ℕ) (hq : q < 2)
    (z : (arithmeticSerreTranslatedCech C L hL).X (q : ℤ)) :
    (((p1TargetCechLaurentCoordinates K n hL).f q).hom z).val =
      (twistCechLaurentEquiv (𝓞 K) 1 (-n - 2) q
        (moduleCechLinearMap
          (((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).app T ≪≫
            p1SerreTargetTwistIso K n hL).hom) q
          (p1GeometricTargetActualCoordinates K n hL q hq z))).val := by
  change (((twistLaurentCechIso (𝓞 K) 1 (-n - 2)).inv.f q).hom
    ((((serreSheafCechFunctorZ (𝓞 K) 1).map _).f q).hom
      (((p1ZeroTranslationIso _).hom.f q).hom z))).val = _
  rw [p1TwistLaurentCechIso_inv_coordinates, p1CechZMap_coordinates,
    p1GeometricTargetActualCoordinates_eq]
  have h := p1ExtendTransport_coordinates
    ((serreSheafCechFunctor (𝓞 K) 1).obj ((Scheme.Modules.pushforward (C).embedding).obj T))
    (ComplexShape.embeddingUpIntGE 0) ComplexShape.embeddingUpNat p1ZeroEmbedding
    q q (by simp) rfl
  have hz := congrArg (fun f => f.hom z) h
  exact congrArg (fun u => (twistCechLaurentEquiv (𝓞 K) 1 (-n - 2) q
    (moduleCechLinearMap
      (((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).app T ≪≫
        p1SerreTargetTwistIso K n hL).hom) q u)).val) hz

/-- The original source augmentation's Laurent coefficient is exactly the
literal zero slot of its original polynomial total map. -/
theorem p1SourceAugmentationLaurent_coefficient (q : ℕ)
    (x : (s3bTotalCech (𝓞 K) 1 (arithmeticSerrePushforward (C).toProjectiveFlatRelativeCurve L hL)
      (by decide)).X (q : ℤ)) :
    (((p1SourceAugmentationLaurent K n hL).f q).hom x).val =
      (((p1ArithmeticAugmentationPolyMap K n).primalTotalMap.f q).hom x).val 0 0 := by
  change (((twistLaurentCechIso (𝓞 K) 1 n).inv.f q).hom
    ((((serreSheafCechFunctorZ (𝓞 K) 1).map _).f q).hom
      (((s3bAugmentation (𝓞 K) 1 _ (by decide)).f q).hom x))).val = _
  rw [p1TwistLaurentCechIso_inv_coordinates, p1CechZMap_coordinates]
  exact (p1AugmentationPrimalTotal_coordinates (𝓞 K) _ n _ q x).symm

/-- In each active finite degree, the original roof trace is literally
Laurent residue on the two original geometric coordinate maps. -/
theorem p1GeometricRoofTrace_component (q : ℕ) (hq : q < 2)
    (z : (arithmeticSerreTranslatedCech C L hL).X (q : ℤ))
    (x : (s3bTotalCech (𝓞 K) 1 (arithmeticSerrePushforward (C).toProjectiveFlatRelativeCurve L hL)
      (by decide)).X (1 - (q : ℤ))) :
    (((s3bTotalTraceMap (𝓞 K) 1
      (arithmeticSerrePushforward (C).toProjectiveFlatRelativeCurve L hL) (by decide)).f q).hom
      (((p1GeometricRoofSection K n hL ≫ arithmeticSerreGeometricRoofLeft C L hL).f q).hom z)) x =
      laurentPairing (1 - (q : ℤ)).toNat
        (((p1SourceAugmentationLaurent K n hL).f (1 - (q : ℤ))).hom x).val
        (((p1TargetCechLaurentCoordinates K n hL).f q).hom z).val := by
  refine (p1GeometricRoofSection_trace_laurent K n hL q hq z x).trans ?_
  have hp :
      ((((p1ArithmeticAugmentationPolyMap K n).primalTotalMap.f (1 - (q : ℤ))).hom x).val 0 0) =
      (((p1SourceAugmentationLaurent K n hL).f (1 - (q : ℤ))).hom x).val := by
    rcases q with _ | _ | q
    · exact (p1SourceAugmentationLaurent_coefficient K n hL 1 x).symm
    · exact (p1SourceAugmentationLaurent_coefficient K n hL 0 x).symm
    · omega
  have ht := (p1GlobalTargetToComplement_laurent K n hL q
    (p1GeometricTargetActualCoordinates K n hL q hq z)).trans
      (p1TargetCechLaurentCoordinates_coefficient K n hL q hq z).symm
  exact congrArg₂ (laurentPairing (1 - (q : ℤ)).toNat) hp ht

/-- The full finite-domain trace square follows from the actual degree
zero and one computations; its other components have zero source. -/
theorem p1AugmentationTrace_laurent_square :
    arithmeticSerreTranslatedModelToCech C L hL ≫
      p1GeometricRoofSection K n hL ≫ arithmeticSerreGeometricRoofLeft C L hL ≫
      arithmeticS3BFiniteTrace (C).toProjectiveFlatRelativeCurve L hL (by change (0 : ℕ) < 1; decide) =
    arithmeticSerreTranslatedModelToCech C L hL ≫ p1TargetCechLaurentCoordinates K n hL ≫
      laurentTraceMap (𝓞 K) 1 n (-n - 2) ≫
      dualCxMap («N» := (1 : ℤ))
        (arithmeticS3BComparison (C).toProjectiveFlatRelativeCurve L hL (by change (0 : ℕ) < 1; decide) ≫
          p1SourceAugmentationLaurent K n hL) := by
  apply HomologicalComplex.hom_ext
  intro k
  by_cases hk0 : k = 0
  · subst k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro x
    have hl := p1FiniteTrace_pointwise
      (arithmeticSerreTranslatedModelToCech C L hL)
      (p1GeometricRoofSection K n hL) (arithmeticSerreGeometricRoofLeft C L hL)
      (s3bTotalTraceMap (𝓞 K) 1
        (arithmeticSerrePushforward (C).toProjectiveFlatRelativeCurve L hL) (by decide))
      (arithmeticS3BComparison (C).toProjectiveFlatRelativeCurve L hL
        (by change (0 : ℕ) < 1; decide)) 0 y x
    have hr := p1LaurentTrace_pointwise n
      (arithmeticSerreTranslatedModelToCech C L hL)
      (p1TargetCechLaurentCoordinates K n hL)
      (arithmeticS3BComparison (C).toProjectiveFlatRelativeCurve L hL
        (by change (0 : ℕ) < 1; decide))
      (p1SourceAugmentationLaurent K n hL) 0 y x
    simpa only [arithmeticS3BFiniteTrace] using hl.trans
      ((p1GeometricRoofTrace_component K n hL 0 (by decide)
        (((arithmeticSerreTranslatedModelToCech C L hL).f 0).hom y)
        (((arithmeticS3BComparison (C).toProjectiveFlatRelativeCurve L hL
          (by change (0 : ℕ) < 1; decide)).f 1).hom x)).trans hr.symm)
  · by_cases hk1 : k = 1
    · subst k
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      apply LinearMap.ext
      intro x
      have hl := p1FiniteTrace_pointwise
        (arithmeticSerreTranslatedModelToCech C L hL)
        (p1GeometricRoofSection K n hL) (arithmeticSerreGeometricRoofLeft C L hL)
        (s3bTotalTraceMap (𝓞 K) 1
          (arithmeticSerrePushforward (C).toProjectiveFlatRelativeCurve L hL) (by decide))
        (arithmeticS3BComparison (C).toProjectiveFlatRelativeCurve L hL
          (by change (0 : ℕ) < 1; decide)) 1 y x
      have hr := p1LaurentTrace_pointwise n
        (arithmeticSerreTranslatedModelToCech C L hL)
        (p1TargetCechLaurentCoordinates K n hL)
        (arithmeticS3BComparison (C).toProjectiveFlatRelativeCurve L hL
          (by change (0 : ℕ) < 1; decide))
        (p1SourceAugmentationLaurent K n hL) 1 y x
      simpa only [arithmeticS3BFiniteTrace] using hl.trans
        ((p1GeometricRoofTrace_component K n hL 1 (by decide)
          (((arithmeticSerreTranslatedModelToCech C L hL).f 1).hom y)
          (((arithmeticS3BComparison (C).toProjectiveFlatRelativeCurve L hL
            (by change (0 : ℕ) < 1; decide)).f 0).hom x)).trans hr.symm)
    · have hz : IsZero ((arithmeticSerreTranslatedModel C L hL).X k) := by
        by_cases hk : k < 0
        · exact (twoTermCochain (N).d).isZero_extend_X (ComplexShape.embeddingUpIntGE 0) k
            (fun q => by change (0 : ℤ) + q ≠ k; omega)
        · letI : (serreTranslatedFiniteModel N (0 : ℤ)).IsStrictlyLE 1 := by
            simpa only [zero_add] using serreTranslatedFiniteModel_isStrictlyLE N (0 : ℤ)
          exact CochainComplex.isZero_of_isStrictlyLE (serreTranslatedFiniteModel N (0 : ℤ))
            1 k (by omega)
      exact hz.eq_of_src _ _

/-- The actual canonical translated finite trace is homotopic to original
Laurent residue between the independently fixed source and target coordinates. -/
theorem p1CanonicalTranslatedTrace_laurent :
    Nonempty (Homotopy (arithmeticS3BSerreTranslatedTwoTermMap C L hL)
      ((p1ZeroTranslationIso (twoTermCochain (N).d)).hom ≫
        p1TargetLaurentCoordinates K n hL ≫ laurentTraceMap (𝓞 K) 1 n (-n - 2) ≫
        dualCxMap («N» := (1 : ℤ)) (p1SourceLaurentCoordinates K n hL) ≫
        (finiteModelShiftedDualTwoTermIsoAt M 1 0 (by decide)).hom)) := by
  let HC := (p1CanonicalTranslatedTrace_augmentation K n hL).some
  let HA := (p1SourceComparison_laurent_homotopy K n hL).some
  have HD := ((dualCxHomotopy («N» := (1 : ℤ)) HA).compLeft
    (arithmeticSerreTranslatedModelToCech C L hL ≫ p1TargetCechLaurentCoordinates K n hL ≫
      laurentTraceMap (𝓞 K) 1 n (-n - 2))).compRight
        (finiteModelShiftedDualTwoTermIsoAt M 1 0 (by decide)).hom
  have HL : Homotopy (p1AugmentationTranslatedTrace K n hL)
      ((p1ZeroTranslationIso (twoTermCochain (N).d)).hom ≫
        p1TargetLaurentCoordinates K n hL ≫ laurentTraceMap (𝓞 K) 1 n (-n - 2) ≫
        dualCxMap («N» := (1 : ℤ)) (p1SourceLaurentCoordinates K n hL) ≫
        (finiteModelShiftedDualTwoTermIsoAt M 1 0 (by decide)).hom) := by
    have hs : p1AugmentationTranslatedTrace K n hL =
        ((arithmeticSerreTranslatedModelToCech C L hL ≫
          p1TargetCechLaurentCoordinates K n hL ≫ laurentTraceMap (𝓞 K) 1 n (-n - 2)) ≫
          dualCxMap («N» := (1 : ℤ))
            (arithmeticS3BComparison (C).toProjectiveFlatRelativeCurve L hL
              (by change (0 : ℕ) < 1; decide) ≫ p1SourceAugmentationLaurent K n hL)) ≫
          (finiteModelShiftedDualTwoTermIsoAt M 1 0 (by decide)).hom := by
      simpa only [p1AugmentationTranslatedTrace, Category.assoc] using
        congrArg
          (fun f : arithmeticSerreTranslatedModel C L hL ⟶
              dualCx (finiteProjectiveModelComplex M) (1 : ℤ) =>
            f ≫ (finiteModelShiftedDualTwoTermIsoAt M 1 0 (by decide)).hom)
          (p1AugmentationTrace_laurent_square K n hL)
    have ht :
        ((arithmeticSerreTranslatedModelToCech C L hL ≫
          p1TargetCechLaurentCoordinates K n hL ≫ laurentTraceMap (𝓞 K) 1 n (-n - 2)) ≫
          dualCxMap («N» := (1 : ℤ)) (p1SourceLaurentCoordinates K n hL)) ≫
          (finiteModelShiftedDualTwoTermIsoAt M 1 0 (by decide)).hom =
        (p1ZeroTranslationIso (twoTermCochain (N).d)).hom ≫
          p1TargetLaurentCoordinates K n hL ≫ laurentTraceMap (𝓞 K) 1 n (-n - 2) ≫
          dualCxMap («N» := (1 : ℤ)) (p1SourceLaurentCoordinates K n hL) ≫
          (finiteModelShiftedDualTwoTermIsoAt M 1 0 (by decide)).hom := by
      simpa only [Category.assoc] using
        congrArg
          (fun f : arithmeticSerreTranslatedModel C L hL ⟶
              (laurentCx (𝓞 K) 1 (-n - 2)).complex =>
            ((f ≫ laurentTraceMap (𝓞 K) 1 n (-n - 2)) ≫
              dualCxMap («N» := (1 : ℤ)) (p1SourceLaurentCoordinates K n hL)) ≫
              (finiteModelShiftedDualTwoTermIsoAt M 1 0 (by decide)).hom)
          (p1TargetModel_laurent_coordinates K n hL)
    exact (Homotopy.ofEq hs).trans (HD.trans (Homotopy.ofEq ht))
  exact ⟨HC.trans HL⟩

/-- The original harmonic projection factorization of the actual translated
trace, retaining the ordinary negative-dual coordinates on the chosen model. -/
def p1HarmonicFactoredTranslatedTrace :
    arithmeticSerreTranslatedModel C L hL ⟶
      (twoTermCochain (DRR.dualD (M).d)).extend (ComplexShape.embeddingUpIntGE 0) :=
  (p1ZeroTranslationIso (twoTermCochain (N).d)).hom ≫
    p1TargetLaurentCoordinates K n hL ≫ harmonicProj (𝓞 K) 1 (-n - 2) ≫
    harmonicTraceMap (𝓞 K) 1 n (-n - 2) ≫
    dualCxMap («N» := (1 : ℤ)) (harmonicProj (𝓞 K) 1 n) ≫
    dualCxMap («N» := (1 : ℤ)) (p1SourceLaurentCoordinates K n hL) ≫
    (finiteModelShiftedDualTwoTermIsoAt M 1 0 (by decide)).hom

/-- The actual canonical trace retracts through the original harmonic
subcomplexes, with both lift choices already removed geometrically. -/
theorem p1CanonicalTranslatedTrace_harmonic :
    Nonempty (Homotopy (arithmeticS3BSerreTranslatedTwoTermMap C L hL)
      (p1HarmonicFactoredTranslatedTrace K n hL)) := by
  let HC := (p1CanonicalTranslatedTrace_laurent K n hL).some
  let HH := (p1LaurentTrace_harmonic_homotopy (𝓞 K) n).some
  have H := (HH.compLeft
    ((p1ZeroTranslationIso (twoTermCochain (N).d)).hom ≫ p1TargetLaurentCoordinates K n hL)).compRight
      (dualCxMap («N» := (1 : ℤ)) (p1SourceLaurentCoordinates K n hL) ≫
        (finiteModelShiftedDualTwoTermIsoAt M 1 0 (by decide)).hom)
  exact ⟨HC.trans (by simpa only [p1HarmonicFactoredTranslatedTrace, Category.assoc] using H)⟩

set_option maxHeartbeats 1000000 in
/-- Reading the harmonic factorization in the original two-term coordinates
gives precisely the two accepted residue components. -/
theorem p1HarmonicFactoredTrace_extract :
    twoTermHomOfCochainMap (twoTermMapOfExtension 0 (p1HarmonicFactoredTranslatedTrace K n hL)) =
      (dualHom (p1SourceHarmonicCoordinates K n M)).comp
        ((p1HarmonicTrace (𝓞 K) n).hom.comp (p1TargetHarmonicCoordinates K n hL N)) := by
  let f : (twoTermCochain (N).d).extend (ComplexShape.embeddingUpIntGE 0) ⟶
      dualCx (finiteProjectiveModelComplex M) 1 :=
    (p1ZeroTranslationIso (twoTermCochain (N).d)).hom ≫
      p1TargetLaurentCoordinates K n hL ≫ harmonicProj (𝓞 K) 1 (-n - 2) ≫
      harmonicTraceMap (𝓞 K) 1 n (-n - 2) ≫
      dualCxMap («N» := (1 : ℤ)) (harmonicProj (𝓞 K) 1 n) ≫
      dualCxMap («N» := (1 : ℤ)) (p1SourceLaurentCoordinates K n hL)
  have hf : p1HarmonicFactoredTranslatedTrace K n hL =
      f ≫ (finiteModelShiftedDualTwoTermIsoAt M 1 0 (by decide)).hom := by
    simp only [p1HarmonicFactoredTranslatedTrace, f, Category.assoc]
  refine (congrArg
    (fun g : (twoTermCochain (N).d).extend (ComplexShape.embeddingUpIntGE 0) ⟶
        (twoTermCochain (DRR.dualD (M).d)).extend (ComplexShape.embeddingUpIntGE 0) =>
      twoTermHomOfCochainMap (twoTermMapOfExtension 0 g)) hf).trans ?_
  apply TwoTermHom.ext'
  · apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro x
    refine (p1FiniteTraceExtraction_zero M f y x).trans ?_
    change _ = p1HarmonicTrace0 (𝓞 K) n
      ((p1TargetHarmonicCoordinates K n hL N).f0 y)
      ((p1SourceHarmonicCoordinates K n M).f1 x)
    have hy : ((p1ZeroTranslationIso (twoTermCochain (N).d)).hom.f 0).hom
        (((twoTermCochain (N).d).extendXIso (ComplexShape.embeddingUpIntGE 0)
          (i := 0) rfl).inv.hom y) =
        ((twoTermCochain (N).d).extendXIso ComplexShape.embeddingUpNat
          (i := 0) rfl).inv.hom y := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
        congrArg
          (fun g : (twoTermCochain (N).d).X 0 ⟶
              ((twoTermCochain (N).d).extend ComplexShape.embeddingUpNat).X 0 => g.hom y)
          (p1ZeroTranslationIso_inv_coordinates (twoTermCochain (N).d) 0)
    simp only [f, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      dualCxMap_f_apply, finiteModelDualInputIso]
    refine (congrArg (fun v => ((harmonicTraceMap (𝓞 K) 1 n (-n - 2)).f 0).hom
      (((harmonicProj (𝓞 K) 1 (-n - 2)).f 0).hom
        (((p1TargetLaurentCoordinates K n hL).f 0).hom v))
      (((harmonicProj (𝓞 K) 1 n).f 1).hom
        (((p1SourceLaurentCoordinates K n hL).f 1).hom
          (((twoTermCochain (M).d).extendXIso ComplexShape.embeddingUpNat
            (i := 1) rfl).inv.hom x)))) hy).trans ?_
    refine (p1HarmonicTrace0_original (𝓞 K) n _ _).trans ?_
    dsimp only [p1TargetHarmonicCoordinates, p1SourceHarmonicCoordinates,
      p1TargetLaurentCoordinates, p1SourceLaurentCoordinates]
    have hcoordinate := congrArg₂
      (fun (a : H0sub (𝓞 K) 1 (-n - 2)) (b : HNsub (𝓞 K) 1 n) =>
        p1HarmonicTrace0 (𝓞 K) n a b)
      (p1ModelHarmonicCoordinates_zero K T (-n - 2)
        ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).app T ≪≫
          p1SerreTargetTwistIso K n hL) N y).symm
      (p1ModelHarmonicCoordinates_one K L n
        ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).app L) M x).symm
    trace "P1HTrace: degree-zero coordinates bound"
    exact hcoordinate
  · apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro x
    refine (p1FiniteTraceExtraction_one M f y x).trans ?_
    change _ = p1HarmonicTrace1 (𝓞 K) n
      ((p1TargetHarmonicCoordinates K n hL N).f1 y)
      ((p1SourceHarmonicCoordinates K n M).f0 x)
    have hy : ((p1ZeroTranslationIso (twoTermCochain (N).d)).hom.f 1).hom
        (((twoTermCochain (N).d).extendXIso (ComplexShape.embeddingUpIntGE 0)
          (i := 1) rfl).inv.hom y) =
        ((twoTermCochain (N).d).extendXIso ComplexShape.embeddingUpNat
          (i := 1) rfl).inv.hom y := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
        congrArg
          (fun g : (twoTermCochain (N).d).X 1 ⟶
              ((twoTermCochain (N).d).extend ComplexShape.embeddingUpNat).X 1 => g.hom y)
          (p1ZeroTranslationIso_inv_coordinates (twoTermCochain (N).d) 1)
    simp only [f, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      dualCxMap_f_apply, finiteModelDualOutputIso]
    refine (congrArg (fun v => ((harmonicTraceMap (𝓞 K) 1 n (-n - 2)).f 1).hom
      (((harmonicProj (𝓞 K) 1 (-n - 2)).f 1).hom
        (((p1TargetLaurentCoordinates K n hL).f 1).hom v))
      (((harmonicProj (𝓞 K) 1 n).f 0).hom
        (((p1SourceLaurentCoordinates K n hL).f 0).hom
          (((twoTermCochain (M).d).extendXIso ComplexShape.embeddingUpNat
            (i := 0) rfl).inv.hom x)))) hy).trans ?_
    refine (p1HarmonicTrace1_original (𝓞 K) n _ _).trans ?_
    dsimp only [p1TargetHarmonicCoordinates, p1SourceHarmonicCoordinates,
      p1TargetLaurentCoordinates, p1SourceLaurentCoordinates]
    have hcoordinate := congrArg₂
      (fun (a : HNsub (𝓞 K) 1 (-n - 2)) (b : H0sub (𝓞 K) 1 n) =>
        p1HarmonicTrace1 (𝓞 K) n a b)
      (p1ModelHarmonicCoordinates_one K T (-n - 2)
        ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).app T ≪≫
          p1SerreTargetTwistIso K n hL) N y).symm
      (p1ModelHarmonicCoordinates_zero K L n
        ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).app L) M x).symm
    trace "P1HTrace: degree-one coordinates bound"
    exact hcoordinate

/-- The unconditional actual P¹ finite trace square, in its original
monomial/residue coordinates. No desired map or trace equality is a premise. -/
theorem p1CanonicalFiniteTrace_harmonic :
    Nonempty (TwoTermHomotopy
      (arithmeticS3BSerreTwoTermComparison C L hL)
      ((dualHom (p1SourceHarmonicCoordinates K n M)).comp
        ((p1HarmonicTrace (𝓞 K) n).hom.comp (p1TargetHarmonicCoordinates K n hL N)))) := by
  let H := (p1CanonicalTranslatedTrace_harmonic K n hL).some
  have H' := twoTermHomotopyOfCochainHomotopy (twoTermMapOfExtension_homotopy 0 H)
  have he := congrArg
    (fun g : TwoTermHom (N).d (DRR.dualD (M).d) =>
      TwoTermHomotopy (arithmeticS3BSerreTwoTermComparison C L hL) g)
    (p1HarmonicFactoredTrace_extract K n hL)
  exact ⟨he.mp H'⟩

end ArithCoh.SerreLambda
