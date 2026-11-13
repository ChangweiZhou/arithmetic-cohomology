import FaltingsRRActualFrozenSerrePointFrame
import FaltingsRRActualFrozenProjectiveDifferentials
import FaltingsRRActualFrozenPacketAtlasMembership
import FaltingsRROriginalLineFramePointUnit
import FaltingsRRActualArithmeticIdealLocalMap

/-! SOURCE ONLY / UNCOMPILED. The point-chart omega frame is compared with
its actual packet-chart frame. Both are pulled back from the literal original
normal/ambient tensor sections. The normal chart k is unchanged. The ambient
change is the original negative-twist cocycle, evaluated by the actual ambient
projection, germ, and point map. No equality of the projective chart labels,
new frame, residue functional, or normalization premise is introduced. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.DRR.Divisor ArithCoh.Projective
open ArithCoh.Archimedean.OriginalAdjunctionTensorCover
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
open scoped Classical TensorProduct

local macro "omegaLocal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualArithmeticIdealLocalMap
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "omegaLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "omegaOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "omegaPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Restricting the original source section does not change its actual point
pullback. This is naturality of the adjunction unit, not a fibre choice. -/
private theorem omegaPoint_section_restrict {X : Scheme.{0}}
    (q : Spec (CommRingCat.of ℂ) ⟶ X) (F : X.Modules)
    {U V : X.Opens} (hVU : V ≤ U)
    (hU : ⊤ ≤ q ⁻¹ᵁ U) (hV : ⊤ ≤ q ⁻¹ᵁ V) (s : Γ(F,U)) :
    canonicalPullbackSection q F V hV (F.presheaf.map (homOfLE hVU).op s) =
      canonicalPullbackSection q F U hU s := by
  have hn := ConcreteCategory.congr_hom
    (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app F).mapPresheaf.naturality
      (homOfLE hVU).op) s
  unfold canonicalPullbackSection
  rw [hn]
  change (((Scheme.Modules.pullback q).obj F).presheaf.map _ ≫
    ((Scheme.Modules.pullback q).obj F).presheaf.map _) _ = _
  rw [← Functor.map_comp]
  congr 2

private theorem omegaPoint_frame_section {X : Scheme.{0}} (F : X.Modules)
    (q : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (qU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hq : qU ≫ U.ι = q)
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (V : X.Opens) (hVU : V ≤ U) (hV : ⊤ ≤ q ⁻¹ᵁ V) (s : Γ(F,V)) :
    (pointPullbackFrameIso F q U qU hq e).hom.app ⊤
      (canonicalPullbackSection q F V hV s) =
    q.appLE V ⊤ hV ((lineCoordinatesOfRestrictionIso e).e V hVU s) := by
  subst q
  simpa only [pointPullbackFrameIso,Scheme.Modules.pullbackCongr,
    Iso.trans_hom,Iso.app_hom,Iso.symm_hom,Functor.mapIso_hom,
    eqToIso.hom,eqToHom_refl,Category.id_comp,pullbackRestrictedProjection,
    canonicalPullbackSection,pullbackSectionTop,Category.assoc] using
      originalLineFrame_pullback_sectionTop e qU V hVU hV s

private theorem omegaPoint_chart_section {X : Scheme.{0}} {ι : Type}
    (U : ι → X.Opens) (g : ChartCocycle U) (i : ι)
    (q : Spec (CommRingCat.of ℂ) ⟶ X)
    (qU : Spec (CommRingCat.of ℂ) ⟶ (U i).toScheme)
    (hq : qU ≫ (U i).ι = q)
    (V : X.Opens) (hVU : V ≤ U i) (hV : ⊤ ≤ q ⁻¹ᵁ V)
    (s : ChartSec U g V) :
    (pointPullbackFrameIso (chartModule U g) q (U i) qU hq
      (chartRestrictIso g i)).hom.app ⊤
        (canonicalPullbackSection q (chartModule U g) V hV s) =
      q.appLE V ⊤ hV (chartSections g i hVU s) := by
  subst q
  simpa only [pointPullbackFrameIso,Scheme.Modules.pullbackCongr,
    Iso.trans_hom,Iso.app_hom,Iso.symm_hom,Functor.mapIso_hom,
    eqToIso.hom,eqToHom_refl,Category.id_comp,pullbackRestrictedProjection,
    canonicalPullbackSection,pullbackSectionTop,Category.assoc] using
      pullbackRestrictedChart_sectionTop U g i qU V hVU hV s

/-- The literal pullbackLocalFrame is the already constructed original local
arithmetic frame, specialized to the actual inverse-image open. -/
private theorem omegaPoint_pullbackLocalFrame {X Y : Scheme.{0}}
    (f : Y ⟶ X) (F : X.Modules) (U : X.Opens)
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    (qV : Spec (CommRingCat.of ℂ) ⟶ (f ⁻¹ᵁ U).toScheme)
    (hqV : qV ≫ (f ⁻¹ᵁ U).ι = q) :
    (pointPullbackFrameIso ((Scheme.Modules.pullback f).obj F) q (f ⁻¹ᵁ U)
      qV hqV (pullbackLocalFrame f F U e)).hom =
    (Scheme.Modules.pullbackComp q f).hom.app F ≫
      (pointPullbackFrameIso F (q ≫ f) U (qV ≫ (f ∣_ U))
        (by rw [Category.assoc,morphismRestrict_ι,← Category.assoc,hqV]) e).hom := by
  have he : actualRRLocalArithmeticFrame f F U e (f ⁻¹ᵁ U) (f ∣_ U)
      (morphismRestrict_ι f U) = pullbackLocalFrame f F U e := by
    apply Iso.ext
    simp only [actualRRLocalArithmeticFrame,pullbackLocalFrame,pullbackRestrictionIso,
      Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Functor.map_comp,Category.assoc]
  simpa only [he] using
    (omegaLocal% actualRRLocalArithmeticFrame_point) f F U e
      (f ⁻¹ᵁ U) (f ∣_ U) (morphismRestrict_ι f U) q qV hqV

/-- An original pulled-back chart generator is the original chart generator
at the same point. The proof checks its coordinate under the actual two
frames and uses their isomorphisms, not a chosen point coordinate. -/
private theorem omegaPoint_pulledChart_generator {X Y : Scheme.{0}} {ι : Type}
    (f : Y ⟶ X) (U : ι → X.Opens) (g : ChartCocycle U) (i : ι)
    (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    (V : Y.Opens) (hVU : V ≤ f ⁻¹ᵁ U i) (hV : ⊤ ≤ q ⁻¹ᵁ V)
    (hU : ⊤ ≤ (q ≫ f) ⁻¹ᵁ U i) :
    ((Scheme.Modules.pullbackComp q f).hom.app (chartModule U g)).app ⊤
      (canonicalPullbackSection q ((Scheme.Modules.pullback f).obj (chartModule U g))
        V hV (((lineCoordinatesOfRestrictionIso
          (pullbackLocalFrame f (chartModule U g) (U i) (chartRestrictIso g i))).e
            V hVU).symm 1)) =
    canonicalPullbackSection (q ≫ f) (chartModule U g) (U i) hU (chartUnitFrame g i) := by
  let qV : Spec (CommRingCat.of ℂ) ⟶ (f ⁻¹ᵁ U i).toScheme :=
    IsOpenImmersion.lift _ q (by
      rintro y ⟨x,rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hVU (hV x trivial))
  have hqV : qV ≫ (f ⁻¹ᵁ U i).ι = q := IsOpenImmersion.lift_fac _ _ _
  let qU := qV ≫ (f ∣_ U i)
  have hqU : qU ≫ (U i).ι = q ≫ f := by
    rw [qU,Category.assoc,morphismRestrict_ι,← Category.assoc,hqV]
  let e := pointPullbackFrameIso (chartModule U g) (q ≫ f) (U i) qU hqU
    (chartRestrictIso g i)
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).1
  have hm := congrArg (fun z => z.app ⊤
    (canonicalPullbackSection q ((Scheme.Modules.pullback f).obj (chartModule U g))
      V hV (((lineCoordinatesOfRestrictionIso
        (pullbackLocalFrame f (chartModule U g) (U i) (chartRestrictIso g i))).e
          V hVU).symm 1)))
    (omegaPoint_pullbackLocalFrame f (chartModule U g) (U i)
      (chartRestrictIso g i) q qV hqV)
  simp only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] at hm
  rw [← hm,
    omegaPoint_frame_section ((Scheme.Modules.pullback f).obj (chartModule U g))
      q (f ⁻¹ᵁ U i) qV hqV
      (pullbackLocalFrame f (chartModule U g) (U i) (chartRestrictIso g i))
      V hVU hV,
    LinearEquiv.apply_symm_apply,map_one]
  change (1 : Γ(Spec (CommRingCat.of ℂ),⊤)) =
    (pointPullbackFrameIso (chartModule U g) (q ≫ f) (U i) qU hqU
      (chartRestrictIso g i)).hom.app ⊤
        (canonicalPullbackSection (q ≫ f) (chartModule U g) (U i) hU
          (chartUnitFrame g i))
  rw [omegaPoint_chart_section U g i (q ≫ f) qU hqU (U i) le_rfl hU,
    chartUnitFrame,LinearEquiv.apply_symm_apply,map_one]

private theorem omegaPoint_chart_transition {X : Scheme.{0}} {ι : Type}
    (U : ι → X.Opens) (g : ChartCocycle U) (i j : ι)
    (q : Spec (CommRingCat.of ℂ) ⟶ X)
    (hi : ⊤ ≤ q ⁻¹ᵁ U i) (hj : ⊤ ≤ q ⁻¹ᵁ U j)
    (hij : ⊤ ≤ q ⁻¹ᵁ (U i ⊓ U j)) :
    canonicalPullbackSection q (chartModule U g) (U j) hj (chartUnitFrame g j) =
      canonicalSectionScalarMap q (U i ⊓ U j) hij (g.transition i j) •
        canonicalPullbackSection q (chartModule U g) (U i) hi (chartUnitFrame g i) := by
  have ht := congrArg
    (canonicalPullbackSectionLinear q (chartModule U g) (U i ⊓ U j) hij)
    (chartUnitFrame_compat g i j)
  change _ = _ at ht
  rw [map_smul] at ht
  change canonicalSectionScalarMap q (U i ⊓ U j) hij (g.transition i j) •
      canonicalPullbackSection q (chartModule U g) (U i ⊓ U j) hij
        ((chartModule U g).presheaf.map (homOfLE inf_le_left).op (chartUnitFrame g i)) =
    canonicalPullbackSection q (chartModule U g) (U i ⊓ U j) hij
      ((chartModule U g).presheaf.map (homOfLE inf_le_right).op (chartUnitFrame g j)) at ht
  rw [omegaPoint_section_restrict q (chartModule U g) inf_le_left hi hij,
    omegaPoint_section_restrict q (chartModule U g) inf_le_right hj hij] at ht
  exact ht.symm

private theorem omegaPoint_tensor_restrict {X : Scheme.{0}} (F G : X.Modules)
    {V W : X.Opens} (e : W ≤ V) (x : Γ(F,V)) (y : Γ(G,V)) :
    (sheafTensor F G).presheaf.map (homOfLE e).op
      (sheafTensorSection F G V (x ⊗ₜ[Γ(X,V)] y)) =
    sheafTensorSection F G W
      (F.presheaf.map (homOfLE e).op x ⊗ₜ[Γ(X,W)]
        G.presheaf.map (homOfLE e).op y) := by
  exact (congrArg (fun z => z (x ⊗ₜ[Γ(X,V)] y))
    (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
      (PresheafOfModules.Monoidal.tensorObj (R:=X.presheaf) F.val G.val)).naturality
        (homOfLE e).op)).symm

private theorem omegaPoint_tensor_unit {X : Scheme.{0}} {ι : Type}
    (q : Spec (CommRingCat.of ℂ) ⟶ X) (F G : X.Modules)
    (U : ι → X.Opens) (A : ∀ i, ModuleTrivialOn F (U i))
    (B : ∀ i, ModuleTrivialOn G (U i)) (hU : (⨆ i, U i) = ⊤)
    (i : ι) (W : X.Opens) (hW : W ≤ U i) (hq : ⊤ ≤ q ⁻¹ᵁ W)
    (x : Γ(F,W)) (y : Γ(G,W)) :
    (originalTensorPullbackIso q U A B hU).hom.app ⊤
      (canonicalPullbackSection q (sheafTensor F G) W hq
        (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y))) =
    sheafTensorSection ((Scheme.Modules.pullback q).obj F)
      ((Scheme.Modules.pullback q).obj G) ⊤
      (canonicalPullbackSection q F W hq x ⊗ₜ[Γ(Spec (CommRingCat.of ℂ),⊤)]
        canonicalPullbackSection q G W hq y) := by
  change (originalTensorPullbackIso q U A B hU).hom.app ⊤
    (pullbackSectionTop q (sheafTensor F G) W hq
      (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y))) = _
  rw [pullbackProjection_sectionTop,originalTensorPullbackIso_unit_tmul q U A B hU i W hW]
  exact omegaPoint_tensor_restrict _ _ hq _ _

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
variable (p : (omegaLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (omegaLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (omegaLines% actualRRPrimeClosure_isIntegral) C₀ p
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((omegaLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "q" => (omegaOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local notation "πP" => complexProjectiveAmbientProjection C₀ w.embedding
local notation "qπ" => (q).val ≫ complexFibreι C₀ w.embedding
local notation "qP" => qπ ≫ C.embedding
local notation "xj" => (q).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "N" => arithmeticNormalDeterminant C
local notation "O" => arithmeticAmbientCanonical C
local notation "ω" => omegaAdj C
local notation "Fibre[" M "]" => GeometricComplexPointFibre (complexLine C₀ w.embedding M) (q).val
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "i₀" => (omegaPoint% originalPointChart) C E w.embedding j₀

open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
variable (i : Fin (C.dimension+1)) (a : chartRing (C.toProjectiveFlatRelativeCurve) w.embedding i)
  (r : principalRing C w.embedding i a) (k : C.regularImmersion.ι)
  (b : Spec (localizedRing C w.embedding i a r) ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap (C.toProjectiveFlatRelativeCurve) w.embedding i
    (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r) ≫
      complexFibreι (C.toProjectiveFlatRelativeCurve) w.embedding = b ≫ (conormalCover C k).ι)
  (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens)
  (hRange : W ≤ (refinedChartMap (C.toProjectiveFlatRelativeCurve) w.embedding i
    (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r)).opensRange)
  (hqW : Set.range ((omegaOrdered% actualRRHorizontalOrderedPoint)
      (C.toProjectiveFlatRelativeCurve) hregular hdim p hp w.embedding j).val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))
local notation "hk" => actualRRFrozenPacketAtlas_mem
  C hregular hdim w p hp j i a r k b h W hRange hqW
local notation "Vi" => originalTensorCover C (k,i)
local notation "V₀" => originalTensorCover C (k,i₀)
local notation "Ui" => standardOpen (𝓞 K) C.dimension i
local notation "U₀" => standardOpen (𝓞 K) C.dimension i₀
local notation "γ" => coordinatePowerCocycle (𝓞 K) C.dimension (-((C.dimension:ℤ)+1))

include hRange hqW in
/-- The packet point lies in its actual original tensor frame (k,i). -/
theorem actualRRFrozenSerrePacketFrame_mem : ⊤ ≤ qπ ⁻¹ᵁ Vi := by
  intro x hx
  have hx' : x = IsLocalRing.closedPoint (CommRingCat.of ℂ) := Subsingleton.elim _ _
  rw [hx']
  have hs := congrArg (fun g => g xj)
    (complexFibreProjectiveEmbedding_projection C₀ w.embedding)
  constructor
  · change C.embedding (complexFibreι C₀ w.embedding xj) ∈ C.regularImmersion.U k
    simpa only [Scheme.Hom.comp_apply] using hs ▸ hk
  · change C.embedding (complexFibreι C₀ w.embedding xj) ∈ Ui
    have hi := actualRRFrozenPacketAmbientChart_mem
      C hregular hdim w p hp j i a r W hRange hqW
    simpa only [Scheme.Hom.comp_apply] using hs ▸ hi

/-- The literal packet-chart source section, with the SAME normal chart k. -/
def actualRRFrozenSerrePacketOmegaSection : Γ(ω,Vi) :=
  sheafTensorSection N O Vi
    (((normalCoordinates C (k,i)).e Vi le_rfl).symm 1 ⊗ₜ[Γ(C.X,Vi)]
      ((ambientCoordinates C (k,i)).e Vi le_rfl).symm 1)

/-- The packet point is defined by the actual source section and canonical
double-pullback comparison, not as a scalar multiple of the old point. -/
def actualRRFrozenSerrePacketOmegaPoint : Fibre[ω] :=
  (((Scheme.Modules.pullbackComp (q).val (complexFibreι C₀ w.embedding)).inv.app ω).app ⊤)
    (canonicalPullbackSection qπ ω Vi
      (actualRRFrozenSerrePacketFrame_mem C hregular hdim w p hp j i a r k b h W hRange hqW)
      (actualRRFrozenSerrePacketOmegaSection C i k))

local notation "h₀" => actualRRFrozenSerreOriginalFrame_mem
  C hregular hdim w p hp j k hk
local notation "hi" => actualRRFrozenSerrePacketFrame_mem
  C hregular hdim w p hp j i a r k b h W hRange hqW
local notation "hPi" => (show ⊤ ≤ qP ⁻¹ᵁ Ui from fun x hx => (hi x hx).2)
local notation "hP₀" => (show ⊤ ≤ qP ⁻¹ᵁ U₀ from fun x hx => (h₀ x hx).2)
local notation "hPov" => (show ⊤ ≤ qP ⁻¹ᵁ (Ui ⊓ U₀) from
  fun x hx => ⟨hPi x hx,hP₀ x hx⟩)

/-- The SAME normal chart has identical point generators after restriction
from either of the two literal common frame opens. -/
private theorem omegaPoint_normal_transition :
    canonicalPullbackSection qπ N V₀ h₀
      (((normalCoordinates C (k,i₀)).e V₀ le_rfl).symm 1) =
    canonicalPullbackSection qπ N Vi hi
      (((normalCoordinates C (k,i)).e Vi le_rfl).symm 1) := by
  let An := lineCoordinatesOfRestrictionIso
    (chartRestrictIso
      (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) k)
  have hov : ⊤ ≤ qπ ⁻¹ᵁ (Vi ⊓ V₀) := fun x hx => ⟨hi x hx,h₀ x hx⟩
  change canonicalPullbackSection qπ N V₀ h₀ ((An.e V₀ inf_le_left).symm 1) =
    canonicalPullbackSection qπ N Vi hi ((An.e Vi inf_le_left).symm 1)
  rw [← omegaPoint_section_restrict qπ N (V:=Vi ⊓ V₀) inf_le_right h₀ hov,
    ← omegaPoint_section_restrict qπ N (V:=Vi ⊓ V₀) inf_le_left hi hov]
  rw [ModuleTrivialOn.symm_res,ModuleTrivialOn.symm_res,map_one,map_one]

/-- The scalar from the actual ambient germ is the scalar of the SAME
projective point morphism on the SAME original projective overlap. -/
private theorem omegaPoint_transition_scalar :
    actualRRFrozenProjectiveTransitionScalar C hregular hdim w p hp j i a r W hRange hqW =
      canonicalSectionScalarMap qP (Ui ⊓ U₀) hPov ((γ).transition i i₀) := by
  let Q := (q).val ≫ iσ
  let Z := Ui ⊓ U₀
  let Zσ := πP ⁻¹ᵁ Z
  have hz : Q (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈ Zσ :=
    actualRRFrozenProjectiveOverlap_mem C hregular hdim w p hp j i a r W hRange hqW
  have htop : ⊤ ≤ Q ⁻¹ᵁ Zσ := by
    rw [Scheme.preimage_eq_top_of_closedPoint_mem Q hz]
  have hfac : Q ≫ πP = qP := by
    dsimp only [Q]
    rw [Category.assoc,complexFibreProjectiveEmbedding_projection,← Category.assoc]
  have hg := ConcreteCategory.congr_hom
    (Scheme.germ_stalkClosedPointTo Q Zσ hz) ((πP).app Z ((γ).transition i i₀))
  have hg' : Scheme.stalkClosedPointTo Q
      ((complexProjectiveAmbient C₀ w.embedding).presheaf.germ Zσ
        (Q (IsLocalRing.closedPoint (CommRingCat.of ℂ))) hz
        ((πP).app Z ((γ).transition i i₀))) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (Q.appLE Zσ ⊤ htop ((πP).app Z ((γ).transition i i₀))) := by
    simpa only [ConcreteCategory.comp_apply,Iso.trans_hom,Functor.mapIso_hom,
      Iso.op_hom,eqToIso.hom,Scheme.Hom.appLE] using hg
  have hc : Q.appLE Zσ ⊤ htop ((πP).app Z ((γ).transition i i₀)) =
      (qP).appLE Z ⊤ hPov ((γ).transition i i₀) := by
    have hm := Scheme.Hom.appLE_comp_appLE Q πP Z Zσ ⊤ le_rfl htop
    have hs := ConcreteCategory.congr_hom hm ((γ).transition i i₀)
    simpa only [Scheme.Hom.appLE,homOfLE_refl,Functor.map_id,Category.comp_id,
      ConcreteCategory.comp_apply,hfac] using hs
  change Scheme.stalkClosedPointTo Q
    ((complexProjectiveAmbient C₀ w.embedding).presheaf.germ Zσ
      (Q (IsLocalRing.closedPoint (CommRingCat.of ℂ))) hz
      ((πP).app Z ((γ).transition i i₀))) =
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((qP).appLE Z ⊤ hPov ((γ).transition i i₀))
  exact hg'.trans (congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom hc)

/-- The actual original ambient source frames have the exact original
negative-twist transition at this point. No projective frame is reselected. -/
private theorem omegaPoint_ambient_transition :
    canonicalPullbackSection qπ O V₀ h₀
      (((ambientCoordinates C (k,i₀)).e V₀ le_rfl).symm 1) =
    actualRRFrozenProjectiveTransitionScalar C hregular hdim w p hp j i a r W hRange hqW •
      canonicalPullbackSection qπ O Vi hi
        (((ambientCoordinates C (k,i)).e Vi le_rfl).symm 1) := by
  let ep := ((moduleSpecΓFunctor (R:=CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullbackComp qπ C.embedding).app
      (omegaPN (𝓞 K) C.dimension))).toLinearEquiv
  apply ep.injective
  rw [map_smul]
  change ((Scheme.Modules.pullbackComp qπ C.embedding).hom.app
      (omegaPN (𝓞 K) C.dimension)).app ⊤
      (canonicalPullbackSection qπ O V₀ h₀
        (((ambientCoordinates C (k,i₀)).e V₀ le_rfl).symm 1)) =
    actualRRFrozenProjectiveTransitionScalar C hregular hdim w p hp j i a r W hRange hqW •
      ((Scheme.Modules.pullbackComp qπ C.embedding).hom.app
        (omegaPN (𝓞 K) C.dimension)).app ⊤
        (canonicalPullbackSection qπ O Vi hi
          (((ambientCoordinates C (k,i)).e Vi le_rfl).symm 1))
  change ((Scheme.Modules.pullbackComp qπ C.embedding).hom.app
      (chartModule (standardOpen (𝓞 K) C.dimension) γ)).app ⊤
      (canonicalPullbackSection qπ
        ((Scheme.Modules.pullback C.embedding).obj
          (chartModule (standardOpen (𝓞 K) C.dimension) γ)) V₀ h₀
        (((lineCoordinatesOfRestrictionIso
          (pullbackLocalFrame C.embedding
            (chartModule (standardOpen (𝓞 K) C.dimension) γ) U₀
            (chartRestrictIso γ i₀))).e V₀ inf_le_right).symm 1)) =
    actualRRFrozenProjectiveTransitionScalar C hregular hdim w p hp j i a r W hRange hqW •
      ((Scheme.Modules.pullbackComp qπ C.embedding).hom.app
        (chartModule (standardOpen (𝓞 K) C.dimension) γ)).app ⊤
        (canonicalPullbackSection qπ
          ((Scheme.Modules.pullback C.embedding).obj
            (chartModule (standardOpen (𝓞 K) C.dimension) γ)) Vi hi
          (((lineCoordinatesOfRestrictionIso
            (pullbackLocalFrame C.embedding
              (chartModule (standardOpen (𝓞 K) C.dimension) γ) Ui
              (chartRestrictIso γ i))).e Vi inf_le_right).symm 1))
  rw [omegaPoint_pulledChart_generator C.embedding (standardOpen (𝓞 K) C.dimension)
      γ i₀ qπ V₀ inf_le_right h₀ hP₀,
    omegaPoint_pulledChart_generator C.embedding (standardOpen (𝓞 K) C.dimension)
      γ i qπ Vi inf_le_right hi hPi,
    omegaPoint_transition_scalar C hregular hdim w p hp j i a r k b h W hRange hqW]
  exact omegaPoint_chart_transition (standardOpen (𝓞 K) C.dimension) γ i i₀
    qP hPi hP₀ hPov

/-- The original omega point-frame transition, retaining both actual source
frames and the actual original overlap scalar. The SAME k occurs on both
sides; the packet chart i need not equal the augmentation chart i₀. -/
theorem actualRRFrozenSerreOriginalOmegaPoint_transition :
    actualRRFrozenSerreOriginalOmegaPoint C hregular hdim w p hp j k hk =
    actualRRFrozenProjectiveTransitionScalar C hregular hdim w p hp j i a r W hRange hqW •
      actualRRFrozenSerrePacketOmegaPoint
        C hregular hdim w p hp j i a r k b h W hRange hqW := by
  let e := ((moduleSpecΓFunctor (R:=CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullbackComp (q).val (complexFibreι C₀ w.embedding)).app ω ≪≫
      originalTensorPullbackIso qπ (originalTensorCover C)
        (normalCoordinates C) (ambientCoordinates C) (cover C))).toLinearEquiv
  have hcancel (z : Γ((Scheme.Modules.pullback qπ).obj ω,⊤)) :
      e (((Scheme.Modules.pullbackComp (q).val (complexFibreι C₀ w.embedding)).inv.app ω).app ⊤ z) =
        (originalTensorPullbackIso qπ (originalTensorCover C)
          (normalCoordinates C) (ambientCoordinates C) (cover C)).hom.app ⊤ z := by
    change (originalTensorPullbackIso qπ (originalTensorCover C)
      (normalCoordinates C) (ambientCoordinates C) (cover C)).hom.app ⊤
      (((Scheme.Modules.pullbackComp (q).val (complexFibreι C₀ w.embedding)).hom.app ω).app ⊤
        (((Scheme.Modules.pullbackComp (q).val (complexFibreι C₀ w.embedding)).inv.app ω).app ⊤ z)) = _
    have hc := congrArg (fun t => t.app ⊤ z)
      ((Scheme.Modules.pullbackComp (q).val (complexFibreι C₀ w.embedding)).app ω).inv_hom_id
    rw [hc]
  apply e.injective
  rw [map_smul]
  unfold actualRRFrozenSerreOriginalOmegaPoint actualRRFrozenSerrePacketOmegaPoint
  rw [hcancel,hcancel]
  unfold actualRRFrozenSerreOriginalOmegaSection actualRRFrozenSerrePacketOmegaSection
  rw [omegaPoint_tensor_unit qπ N O (originalTensorCover C)
      (normalCoordinates C) (ambientCoordinates C) (cover C) (k,i₀) V₀ le_rfl h₀,
    omegaPoint_tensor_unit qπ N O (originalTensorCover C)
      (normalCoordinates C) (ambientCoordinates C) (cover C) (k,i) Vi le_rfl hi,
    omegaPoint_normal_transition C hregular hdim w p hp j i a r k b h W hRange hqW,
    omegaPoint_ambient_transition C hregular hdim w p hp j i a r k b h W hRange hqW]
  simp only [Scheme.Modules.smul_Spec_def,TensorProduct.tmul_smul,map_smul]

end ArithCoh.Faltings.RiemannRochConstruction
