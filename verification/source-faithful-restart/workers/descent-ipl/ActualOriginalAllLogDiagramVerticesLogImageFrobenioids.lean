import ActualOriginalAllLogDiagramVerticesLogImages

/-!
# The literal log-packet image's rational-function Frobenioid presentation

IUT III3.7(i), Example3.6(i), pp106-110. The literal field image is already
forced by the SAME chosen successor-localization/predecessor interpretation.
Here its WHOLE actual multiplicative unit group replaces the original unit
group using that forced field isomorphism. The original integral divisors,
arch metrics, Frobenius degrees, zero divisors and localizations stay intact.
This is the rational-function-torsor coordinate presentation on the source
prime set, not a claim that a freely chosen field embedding supplies the full
source F'_LGP or its local Psi systems. The localization targets below are
explicitly the original SUCCESSOR native coordinate categories; transport to
the PREDECESSOR logarithmic Psi/Frobenioid targets is still the separate joint
III3.4/3.7 source identification. No mod vertical naturality is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesLogImageFrobenioids
open CategoryTheory NumberField Iut.Frobenioid
open ActualOriginalAllLogDiagramVerticesNative ActualOriginalAllLogDiagramVerticesPackets
open ActualOriginalAllLogDiagramVerticesLogImages
open ActualOriginalAllLogDiagramVerticesArithmetic
variable (h27 : AffOrbicurve.CanLift27.{u}) (S : Vertex h27) (j : Stages h27 S)
  (C : PredecessorCapsule h27 S j) (I : FieldInterpretation h27 S j C)
  (a : Labels S.initial j)

abbrev imageFunctions : GrpOn.{u} Pt :=
  constGrpOn (Additive (ImageField h27 S j C I a)ˣ)

/-- The forced tautological map on ALL rational functions, before realification. -/
def functionEquiv : Additive (Field h27 S)ˣ ≃+ Additive (ImageField h27 S j C I a)ˣ :=
  (imageUnits h27 S j C I a).toAdditive

/-- Orders and metrics of an image rational function are those of its unique
actual WHOLE successor-field preimage. No scalar normalization is introduced. -/
def imagePrincipal : Additive (ImageField h27 S j C I a)ˣ →+ Divisors (Field h27 S) :=
  (principalDivisor (Field h27 S)).comp (functionEquiv h27 S j C I a).symm.toAddMonoidHom

abbrev imageDivisor : DivHom (imageFunctions h27 S j C I a)
    (phi (Field h27 S)).toGrpOn := constDivHom (imagePrincipal h27 S j C I a)

/-- Genuine rational-function image model using the SAME original prime coordinates. -/
abbrev ImageModel :=
  Model (phi (Field h27 S)) (imageFunctions h27 S j C I a) (imageDivisor h27 S j C I a)

def toImage : Arithmetic (Field h27 S) ⥤ ImageModel h27 S j C I a where
  obj X := ⟨X.base,X.α⟩
  map f :=
    { deg := f.deg
      base := f.base
      div := f.div
      div_mem := f.div_mem
      u := functionEquiv h27 S j C I a f.u
      rel := by
        change (f.deg : ℕ) • _ + f.div = _ +
          principalDivisor (Field h27 S)
            ((functionEquiv h27 S j C I a).symm (functionEquiv h27 S j C I a f.u))
        rw [AddEquiv.symm_apply_apply]
        exact f.rel }
  map_id X := by
    apply Model.hom_ext <;> try rfl
    exact (functionEquiv h27 S j C I a).map_zero
  map_comp f g := by
    apply Model.hom_ext <;> try rfl
    change functionEquiv h27 S j C I a (g.u + (g.deg : ℕ) • f.u) =
      functionEquiv h27 S j C I a g.u + (g.deg : ℕ) • functionEquiv h27 S j C I a f.u
    rw [(functionEquiv h27 S j C I a).map_add]
    exact congrArg (fun z => functionEquiv h27 S j C I a g.u + z)
      (map_nsmul (functionEquiv h27 S j C I a).toAddMonoidHom (g.deg : ℕ) f.u)

def fromImage : ImageModel h27 S j C I a ⥤ Arithmetic (Field h27 S) where
  obj X := ⟨X.base,X.α⟩
  map f :=
    { deg := f.deg
      base := f.base
      div := f.div
      div_mem := f.div_mem
      u := (functionEquiv h27 S j C I a).symm f.u
      rel := f.rel }
  map_id X := by
    apply Model.hom_ext <;> try rfl
    exact (functionEquiv h27 S j C I a).symm.map_zero
  map_comp f g := by
    apply Model.hom_ext <;> try rfl
    change (functionEquiv h27 S j C I a).symm (g.u + (g.deg : ℕ) • f.u) =
      (functionEquiv h27 S j C I a).symm g.u +
        (g.deg : ℕ) • (functionEquiv h27 S j C I a).symm f.u
    rw [(functionEquiv h27 S j C I a).symm.map_add]
    exact congrArg (fun z => (functionEquiv h27 S j C I a).symm g.u + z)
      (map_nsmul (functionEquiv h27 S j C I a).symm.toAddMonoidHom (g.deg : ℕ) f.u)

/-- The image presentation is genuinely equivalent, not merely an object map. -/
def unitIso : 𝟭 (Arithmetic (Field h27 S)) ≅
    toImage h27 S j C I a ⋙ fromImage h27 S j C I a :=
  NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    change f ≫ 𝟙 Y = 𝟙 X ≫
      (fromImage h27 S j C I a).map ((toImage h27 S j C I a).map f)
    rw [Category.comp_id,Category.id_comp]
    apply Model.hom_ext <;> try rfl
    exact ((functionEquiv h27 S j C I a).symm_apply_apply f.u).symm)

def counitIso : fromImage h27 S j C I a ⋙ toImage h27 S j C I a ≅
    𝟭 (ImageModel h27 S j C I a) :=
  NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    change (toImage h27 S j C I a).map ((fromImage h27 S j C I a).map f) ≫ 𝟙 Y =
      𝟙 X ≫ f
    dsimp only [toImage,fromImage]
    rw [Category.comp_id,Category.id_comp]
    apply Model.hom_ext <;> try rfl
    exact (functionEquiv h27 S j C I a).apply_symm_apply f.u)

def imageEquivalence : Arithmetic (Field h27 S) ≌ ImageModel h27 S j C I a where
  functor := toImage h27 S j C I a
  inverse := fromImage h27 S j C I a
  unitIso := unitIso h27 S j C I a
  counitIso := counitIso h27 S j C I a
  functor_unitIso_comp X := by
    change (toImage h27 S j C I a).map (𝟙 X) ≫ 𝟙 _ = 𝟙 _
    simp

@[simp] theorem toImage_function {X Y : Arithmetic (Field h27 S)} (f : X ⟶ Y) :
    ((toImage h27 S j C I a).map f).u =
      Additive.ofMul (imageUnits h27 S j C I a f.u.toMul) := rfl

@[simp] theorem toImage_degree {X Y : Arithmetic (Field h27 S)} (f : X ⟶ Y) :
    ((toImage h27 S j C I a).map f).deg = f.deg := rfl

@[simp] theorem imagePrincipal_tautological (f : Additive (Field h27 S)ˣ) :
    imagePrincipal h27 S j C I a (functionEquiv h27 S j C I a f) =
      principalDivisor (Field h27 S) f :=
  congrArg (principalDivisor (Field h27 S))
    ((functionEquiv h27 S j C I a).symm_apply_apply f)

/-- True realification of the image presentation; no native-rho rescaling. -/
def imageRealify : ImageModel h27 S j C I a ⥤ GlobalRealified (Field h27 S) :=
  fromImage h27 S j C I a ⋙ ActualOriginalAllLogDiagramVerticesArithmetic.realify (Field h27 S)

/-- The true source realification square, with all native rho coordinates unchanged. -/
def realificationSquare :
    toImage h27 S j C I a ⋙ imageRealify h27 S j C I a ≅
      ActualOriginalAllLogDiagramVerticesArithmetic.realify (Field h27 S) :=
  Functor.isoWhiskerRight (unitIso h27 S j C I a).symm
    (ActualOriginalAllLogDiagramVerticesArithmetic.realify (Field h27 S))

/-- ALL original SUCCESSOR native localization arrows in the same coordinates.
This does not declare them to be the predecessor logarithmic Psi localizations. -/
def imageLocalize (w : AllPlaces h27 S) :
    ImageModel h27 S j C I a ⥤ LocalRealified h27 S w :=
  imageRealify h27 S j C I a ⋙
    ActualArchGlobalLocalization.localization (selectedPlace h27 S) w

@[simp] theorem imageLocalize_object (w : AllPlaces h27 S)
    (X : Arithmetic (Field h27 S)) :
    (imageLocalize h27 S j C I a w).obj ((toImage h27 S j C I a).obj X) =
      (MOD_localization h27 S w).obj X := rfl

end Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesLogImageFrobenioids
