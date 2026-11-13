import RequestProject.Archimedean.ThetaFamily.OrderedParameterFibre
import RequestProject.Archimedean.ThetaFamily.OriginalClosedIdealPullbackMap
import RequestProject.Archimedean.ThetaFamily.OriginalIdealComplementFrame
import RequestProject.RelativeCanonical.PullbackLocalFramesCore
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# The same original ideal pullback map away from its point

The actual cartesian graph square identifies the inverse image of the graph
support complement with the original point complement. On that open the
source inclusion is invertible by restriction/pullback naturality and the
original ideal complement theorem. The target inclusion is invertible by
the same original complement theorem. The already-constructed global map's
literal inclusion square therefore makes that one map invertible there.

No pullback preservation of kernels is used. The final endpoint applies on
every original subopen of the complement, as needed by the sheaf local
isomorphism criterion. The affine point chart and whole-fibre gluing are
kept in their separate owners.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion.OffSupportSections

namespace ArithCoh.Archimedean.ThetaFamily

/-- The retained five-factor restriction/pullback comparison is natural.
This is the exact short natural-isomorphism argument of the accepted
OriginalPointIdealFrameTransport owner, whose helper is private. -/
private theorem offPointRestriction_naturality {X Y : Scheme.{0}}
    (f : X ⟶ Y) {F G : Y.Modules} (a : F ⟶ G) (V : Y.Opens) :
    (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).map
        ((Scheme.Modules.pullback f).map a) ≫ (pullbackRestrictionIso f G V).hom =
      (pullbackRestrictionIso f F V).hom ≫
        (Scheme.Modules.pullback (f ∣_ V)).map
          ((Scheme.Modules.restrictFunctor V.ι).map a) := by
  let e : Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι ≅
      Scheme.Modules.restrictFunctor V.ι ⋙ Scheme.Modules.pullback (f ∣_ V) :=
    Functor.isoWhiskerLeft (Scheme.Modules.pullback f)
        (Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ V).ι) ≪≫
      Scheme.Modules.pullbackComp (f ⁻¹ᵁ V).ι f ≪≫
      Scheme.Modules.pullbackCongr (morphismRestrict_ι f V).symm ≪≫
      (Scheme.Modules.pullbackComp (f ∣_ V) V.ι).symm ≪≫
      Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback V.ι).symm
        (Scheme.Modules.pullback (f ∣_ V))
  exact e.hom.naturality a

/-- Only invertibility of a restricted map is transported, not a kernel. -/
private theorem offPointPulledMap_isIso {X Y : Scheme.{0}}
    (f : X ⟶ Y) {F G : Y.Modules} (a : F ⟶ G) (V : Y.Opens)
    [IsIso ((Scheme.Modules.restrictFunctor V.ι).map a)] :
    IsIso ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).map
      ((Scheme.Modules.pullback f).map a)) := by
  let eF := pullbackRestrictionIso f F V
  let eG := pullbackRestrictionIso f G V
  have h := offPointRestriction_naturality f a V
  have ha : (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).map
      ((Scheme.Modules.pullback f).map a) =
      eF.hom ≫ (Scheme.Modules.pullback (f ∣_ V)).map
        ((Scheme.Modules.restrictFunctor V.ι).map a) ≫ eG.inv := by
    apply (cancel_mono eG.hom).1
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h
  rw [ha]
  infer_instance

private theorem offPointIdealRestriction_isIso {X : Scheme.{0}}
    (I : X.IdealSheafData) (U : X.Opens)
    (hU : U ≤ complementOpen I.subschemeι) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map I.toModulesι) := by
  apply (Scheme.Modules.Hom.isIso_iff_isIso_app).mpr
  intro V
  change IsIso (I.toModulesι.app (U.ι ''ᵁ V))
  exact originalIdealInclusion_isIso_offSupport I (U.ι ''ᵁ V)
    ((U.ι_image_le V).trans hU)

private theorem offPointIdealComplement_eq {P X : Scheme.{0}}
    (q : P ⟶ X) [IsClosedImmersion q] :
    complementOpen q.ker.subschemeι = complementOpen q := by
  ext x
  change (x ∉ Set.range q.ker.subschemeι) ↔ x ∉ Set.range q
  rw [q.ker.range_subschemeι, Scheme.Hom.support_ker,
    q.isClosedEmbedding.isClosed_range.closure_eq]

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _) (i : Fin n)

local notation "X" => complexFibre C σ
local notation "f" => complexFibreMap C σ
local notation "j" => orderedFibreMap C σ n b hb
local notation "q" => (Subtype.val (orderedFibrePoint C σ n b hb i) :
  Spec (CommRingCat.of ℂ) ⟶ complexFibre C σ)
local notation "s" => graphOver (complexFibreMap C σ)
  (orderedParameterPoint C σ n i) (orderedParameterPoint_over C σ n i)

private instance offPointGraphClosed : IsClosedImmersion s := by
  letI : IsProper f := complexFibreMap_isProper C σ
  exact familySection_closed (orderedProjection C σ n)
    ⟨s, graphOver_snd f (orderedParameterPoint C σ n i)
      (orderedParameterPoint_over C σ n i)⟩

private instance offPointPointClosed : IsClosedImmersion q := by
  letI : IsProper f := complexFibreMap_isProper C σ
  exact familySection_closed f (orderedFibrePoint C σ n b hb i)

/-- The actual cartesian graph square gives equality of the actual ranges. -/
theorem orderedFibreGraph_range : Set.range q = j ⁻¹' Set.range s := by
  let H := orderedFibrePoint_graph_isPullback C σ n b hb i
  exact (AlgebraicGeometry.range_eq_range_of_surjective q (pullback.fst j s)
    H.isoPullback.hom H.isoPullback_hom_fst).trans (Scheme.Pullback.range_fst j s)

/-- The graph's original ideal-support complement pulled back to the fibre. -/
def orderedFibreOffPointOpen : (X).Opens :=
  j ⁻¹ᵁ complementOpen (s).ker.subschemeι

local notation "O" => orderedFibreOffPointOpen C σ n b hb i

/-- This is exactly the complement of the original point, including its
whole Spec-complex image; it is not an independently chosen off-point set. -/
theorem orderedFibreOffPointOpen_eq : O = complementOpen q := by
  ext x
  change (j x ∉ Set.range (s).ker.subschemeι) ↔ x ∉ Set.range q
  rw [(s).ker.range_subschemeι, Scheme.Hom.support_ker,
    (s).isClosedEmbedding.isClosed_range.closure_eq,
    orderedFibreGraph_range C σ n b hb i]
  rfl

/-- On the whole original point complement, the restriction of the same
global original ideal map is invertible. Both inclusions, rather than any
kernel-preservation premise, supply the invertibility. -/
theorem orderedIdealPullback_offPoint_isIso :
    IsIso ((Scheme.Modules.restrictFunctor (O).ι).map
      (originalClosedIdealPullbackMap q b j s (orderedFibrePoint_graph C σ n b hb i))) := by
  let V := complementOpen (s).ker.subschemeι
  let Ru := Scheme.Modules.restrictFunctor (O).ι
  let α := originalClosedIdealPullbackMap q b j s (orderedFibrePoint_graph C σ n b hb i)
  haveI : IsIso ((Scheme.Modules.restrictFunctor V.ι).map (s).ker.toModulesι) :=
    offPointIdealRestriction_isIso (s).ker V le_rfl
  haveI hsource : IsIso (Ru.map ((Scheme.Modules.pullback j).map (s).ker.toModulesι)) :=
    offPointPulledMap_isIso j (s).ker.toModulesι V
  haveI htarget : IsIso (Ru.map (q).ker.toModulesι) :=
    offPointIdealRestriction_isIso (q).ker O
      (le_of_eq ((orderedFibreOffPointOpen_eq C σ n b hb i).trans
        (offPointIdealComplement_eq q).symm))
  have h : Ru.map α ≫ Ru.map (q).ker.toModulesι =
      Ru.map ((Scheme.Modules.pullback j).map (s).ker.toModulesι) ≫
        Ru.map (pullbackUnitIso j).hom := by
    rw [← Ru.map_comp, originalClosedIdealPullbackMap_inclusion, Ru.map_comp]
  have ha : Ru.map α =
      (Ru.map ((Scheme.Modules.pullback j).map (s).ker.toModulesι) ≫
        Ru.map (pullbackUnitIso j).hom) ≫ inv (Ru.map (q).ker.toModulesι) := by
    apply (cancel_mono (Ru.map (q).ker.toModulesι)).1
    simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using h
  have hunit : IsIso (Ru.map (pullbackUnitIso j).hom) :=
    (Ru.mapIso (pullbackUnitIso j)).isIso_hom
  change IsIso (Ru.map α)
  rw [ha]
  exact IsIso.comp_isIso' (IsIso.comp_isIso' hsource hunit)
    (IsIso.inv_isIso («f» := Ru.map (q).ker.toModulesι))

/-- Bijectivity on every original subopen of the point complement. This is
the literal component of the single global map used by the global criterion. -/
theorem orderedIdealPullback_bijective_offPoint (W : (X).Opens)
    (hW : W ≤ complementOpen q) :
    Function.Bijective
      ((originalClosedIdealPullbackMap q b j s
        (orderedFibrePoint_graph C σ n b hb i)).app W) := by
  letI := orderedIdealPullback_offPoint_isIso C σ n b hb i
  have hWO : W ≤ O := by
    rw [orderedFibreOffPointOpen_eq C σ n b hb i]
    exact hW
  have himage : (O).ι ''ᵁ ((O).ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hWO]
  rw [← himage]
  change Function.Bijective
    (((Scheme.Modules.restrictFunctor (O).ι).map
      (originalClosedIdealPullbackMap q b j s
        (orderedFibrePoint_graph C σ n b hb i))).app ((O).ι ⁻¹ᵁ W))
  exact ConcreteCategory.bijective_of_isIso _

end ArithCoh.Archimedean.ThetaFamily
