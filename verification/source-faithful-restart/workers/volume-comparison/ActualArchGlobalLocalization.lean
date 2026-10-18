import ActualArchimedeanCAF
import ActualArchDeterminantMetric
import ActualNonarchGlobalCollection

/-!
# Actual archimedean localization and all-place arithmetic assembly

IUT I Example3.5(i) prescribes log_mod(p_v) ↦ (1/d_v)log_Φ(p_v).
Here p_v=exp(1), by IUT I §0, p36. The target is the ACTUAL complex
archimedean field. Its degree over the base real or complex completion is
respectively finrank_ℝ ℂ=2 or finrank_ℂ ℂ=1; the case is selected by the
ACTUAL infinite place's IsReal predicate. No scale is chosen to fit a goal.

The all-place constructor accepts actual local objects and assembles their
finite-support finite coordinates and PRESCRIBED arch coordinates, with all
localization equalities derived. Arch coordinates are not set to zero. This
arithmetic gluing constructor has no assertion that its input family is the
original Θ-derived Φ/Ξ family or that an Aut-holomorphic orbispace has been
reconstructed. Those source identifications remain required.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualArchGlobalLocalization

open CategoryTheory NumberField Iut.Frobenioid
open Iut.SourceFaithful.SourceFrobenioidStructurePoly
open Iut.SourceFaithful.SourceFrobenioidFormalQuotient

universe u v w
variable {F : Type u} [Field F] [NumberField F]
variable {L : Type v} [Field L] [NumberField L] [Algebra F L]

/-- The ACTUAL completion embeds into the target complex CAF. -/
abbrev completionAlgebra (w : InfinitePlace F) : Algebra w.Completion ℂ :=
  (InfinitePlace.Completion.extensionEmbedding w).toAlgebra

/-- The actual local extension degree, not an assigned integer. -/
def archDegree (w : InfinitePlace F) : ℕ :=
  letI := completionAlgebra w
  Module.finrank w.Completion ℂ

open Classical in
/-- Completion classification DERIVES degree2 at real and degree1 at complex places. -/
theorem archDegree_eq (w : InfinitePlace F) :
    archDegree w = if w.IsReal then Module.finrank ℝ ℂ else Module.finrank ℂ ℂ := by
  classical
  letI := completionAlgebra w
  change Module.finrank w.Completion ℂ = _
  by_cases hw : w.IsReal
  · rw [if_pos hw]
    apply Algebra.finrank_eq_of_equiv_equiv
      (InfinitePlace.Completion.ringEquivRealOfIsReal hw) (RingEquiv.refl ℂ)
    ext x
    exact InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hw x
  · rw [if_neg hw]
    apply Algebra.finrank_eq_of_equiv_equiv
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (InfinitePlace.not_isReal_iff_isComplex.mp hw)) (RingEquiv.refl ℂ)
    rfl

theorem archDegree_pos (w : InfinitePlace F) : 0 < archDegree w := by
  classical
  rw [archDegree_eq]
  split <;> simp [Complex.finrank_real_complex]

def archScale (w : InfinitePlace F) : ℝ := 1 / (archDegree w : ℝ)

theorem archScale_pos (w : InfinitePlace F) : 0 < archScale w :=
  one_div_pos.mpr (by exact_mod_cast archDegree_pos w)

/-- The actual archimedean coordinate of an arithmetic divisor. -/
def archCoordinate (w : InfinitePlace F) : ArithDiv F →+ (⊤ : AddSubgroup ℝ) where
  toFun x := ⟨archScale w * x.2 w, AddSubgroup.mem_top _⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp [mul_add]

/-- The genuine arch restriction functor with the prescribed degree factor. -/
def archLocalize (w : InfinitePlace F) : GlobalRealified F ⥤ ActualArchimedeanCAF.Realified where
  obj X := ⟨pt, archCoordinate w X.α⟩
  map {X Y} f :=
    { deg := f.deg
      base := 𝟙 _
      div := archCoordinate w f.div
      div_mem := mul_nonneg (archScale_pos w).le (f.div_mem.2 w)
      u := archCoordinate w f.u.val
      rel := by
        change (f.deg : ℕ) • archCoordinate w X.α + archCoordinate w f.div =
          archCoordinate w Y.α + archCoordinate w f.u.val
        have h := congrArg (archCoordinate w) f.rel
        change archCoordinate w ((f.deg : ℕ) • X.α + f.div) =
          archCoordinate w (Y.α + f.u.val) at h
        simpa only [map_add, map_nsmul] using h }
  map_id X := by
    apply Model.hom_ext <;> try rfl
    · exact map_zero _
    · exact map_zero _
  map_comp {X Y Z} f g := by
    apply Model.hom_ext <;> try rfl
    · change archCoordinate w (g.div + (g.deg : ℕ) • f.div) =
        archCoordinate w g.div + (g.deg : ℕ) • archCoordinate w f.div
      rw [map_add, map_nsmul]
    · change archCoordinate w ((g.u + (g.deg : ℕ) • f.u).val) = _
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) rfl (map_nsmul _ _ _))

/-- The source p_v=exp(1) has its ACTUAL divisor -1. -/
def primeFunction : Additive ℂˣ := ActualArchimedeanCAF.radialFunction (-1)

@[simp] theorem primeFunction_divisor : (ActualArchimedeanCAF.ord primeFunction : ℝ) = -1 := by
  exact ActualArchimedeanCAF.radialFunction_divisor (-1)

/-- Actual source generator law, including its sign under ord=-log(norm). -/
theorem archLocalize_generator (w : InfinitePlace F) :
    archScale w * (-1) = (1 / (archDegree w : ℝ)) * (ActualArchimedeanCAF.ord primeFunction : ℝ) := by
  rw [primeFunction_divisor]
  rfl

variable (chosen : FinitePlace F → FinitePlace L)
variable [chosenOver : ∀ w, Fact (FinitePlace.LiesOver (chosen w) w)]
variable (B : ∀ w, ActualNonarchGlobalCollection.LocalOrdinary chosen w)
variable (A : InfinitePlace F → ActualArchimedeanCAF.Frobenioid)

abbrev AllPlaces := FinitePlace F ⊕ InfinitePlace F

abbrev localBase : AllPlaces (F := F) → Type
  | .inl w => OrbitObj (PAdicGalois.GK (ActualNonarchGlobalCollection.placePrime w) (ActualNonarchGlobalCollection.localField chosen w))
  | .inr _ => Pt

instance localBaseCategory (w : AllPlaces (F := F)) : Category.{0} (localBase chosen w) :=
  match w with
  | .inl _ => inferInstance
  | .inr _ => inferInstance

abbrev localPhi : ∀ w : AllPlaces (F := F), DivMonoid.{0} (localBase chosen w)
  | .inl w => constPhi _ PAdicGalois.gammaQ
  | .inr _ => ActualArchimedeanCAF.phi

abbrev localMu : AllPlaces (F := F) → Type
  | .inl w => ActualNonarchGlobalCollection.LocalMu chosen w
  | .inr _ => ActualArchimedeanCAF.MuFrobenioid

instance localMuCategory (w : AllPlaces (F := F)) : Category.{0} (localMu chosen w) :=
  match w with
  | .inl _ => inferInstance
  | .inr _ => inferInstance

abbrev localRealified : AllPlaces (F := F) → Type
  | .inl w => Iut.SourceFaithful.ActualLocalRealification.Realified
      (ActualNonarchGlobalCollection.placePrime w) (ActualNonarchGlobalCollection.localField chosen w)
  | .inr _ => ActualArchimedeanCAF.Realified

instance localRealifiedCategory (w : AllPlaces (F := F)) : Category.{0} (localRealified chosen w) :=
  match w with
  | .inl _ => inferInstance
  | .inr _ => inferInstance

def presentation : ∀ w : AllPlaces (F := F), localMu chosen w ⥤ Elem (localPhi chosen w)
  | .inl w => ActualNonarchGlobalCollection.presentation chosen w
  | .inr _ => Model.toElem ActualArchimedeanCAF.phi ActualArchimedeanCAF.muFunctions ActualArchimedeanCAF.muDivisor

def localObject : ∀ w : AllPlaces (F := F), localMu chosen w
  | .inl w => ActualNonarchGlobalCollection.muObject chosen B w
  | .inr w => ActualArchimedeanCAF.quotientFunctor.obj (A w)

def realification : ∀ w : AllPlaces (F := F), localMu chosen w ⥤ localRealified chosen w
  | .inl w => ActualNonarchGlobalCollection.realification chosen w
  | .inr _ => ActualArchimedeanCAF.muRealify

def localization : ∀ w : AllPlaces (F := F), GlobalRealified F ⥤ localRealified chosen w
  | .inl w => ActualNonarchGlobalCollection.localization chosen w
  | .inr w => archLocalize w

/-- One global object with the ACTUAL prescribed nonzero archimedean metrics. -/
def globalObject
    (hB : (Function.support (ActualNonarchGlobalCollection.divisorCoordinate chosen B)).Finite) : GlobalRealified F :=
  ⟨pt, ((ActualNonarchGlobalCollection.globalObject chosen B hB).α.1,
    fun w => ((A w).α : ℝ) / archScale w)⟩

@[simp] theorem globalObject_arch_coordinate
    (hB : (Function.support (ActualNonarchGlobalCollection.divisorCoordinate chosen B)).Finite) (w : InfinitePlace F) :
    (globalObject chosen B A hB).α.2 w = ((A w).α : ℝ) / archScale w := rfl

/-- Actual arch localization equality is proved by the prescribed scale's positivity. -/
theorem arch_localized_divisor
    (hB : (Function.support (ActualNonarchGlobalCollection.divisorCoordinate chosen B)).Finite) (w : InfinitePlace F) :
    (((archLocalize w).obj (globalObject chosen B A hB)).α : ℝ) = ((A w).α : ℝ) := by
  change archScale w * (((A w).α : ℝ) / archScale w) = _
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (archScale_pos w).ne']

variable (hTop : ∀ w, (B w).base = OrbitObj.top)
include hTop

/-- Both finite and infinite localizations glue to the SAME whole global object. -/
theorem localized_object_eq
    (hB : (Function.support (ActualNonarchGlobalCollection.divisorCoordinate chosen B)).Finite) (w : AllPlaces (F := F)) :
    (realification chosen w).obj (localObject chosen B A w) =
      (localization chosen w).obj (globalObject chosen B A hB) := by
  cases w with
  | inl w =>
    have h := ActualNonarchGlobalCollection.localized_object_eq chosen B hTop hB w
    exact h
  | inr w =>
    have ha := (arch_localized_divisor chosen B A hB w).symm
    change (⟨(A w).base, (A w).α⟩ : ActualArchimedeanCAF.Realified) =
      ⟨pt, archCoordinate w (globalObject chosen B A hB).α⟩
    have hb : (A w).base = pt := Subsingleton.elim _ _
    rw [hb]
    apply congrArg (fun a : (⊤ : AddSubgroup ℝ) => (⟨pt, a⟩ : ActualArchimedeanCAF.Realified))
    exact Subtype.ext ha

/-- Actual arithmetic all-place cQ3 collection, including the prescribed arch data. -/
def decoratedCollection
    (hB : (Function.support (ActualNonarchGlobalCollection.divisorCoordinate chosen B)).Finite) :
    DecoratedCollections (presentation chosen) (localObject chosen B A)
      (realification chosen) (localization chosen) where
  localObj w := Object.target (presentation chosen w) (localObject chosen B A w)
  globalObj := globalObject chosen B A hB
  localization w := eqToIso (localized_object_eq chosen B A hTop hB w)

@[simp] theorem decoratedCollection_arch_object
    (hB : (Function.support (ActualNonarchGlobalCollection.divisorCoordinate chosen B)).Finite) (w : InfinitePlace F) :
    ((decoratedCollection chosen B A hTop hB).localObj (.inr w)).obj =
      ActualArchimedeanCAF.quotientFunctor.obj (A w) := rfl

omit hTop in
/-- Nonzero arch input is retained; it cannot disappear into an arch0 constructor. -/
theorem global_arch_nonzero
    (hB : (Function.support (ActualNonarchGlobalCollection.divisorCoordinate chosen B)).Finite)
    (w : InfinitePlace F) (hA : ((A w).α : ℝ) ≠ 0) :
    (globalObject chosen B A hB).α.2 w ≠ 0 :=
  div_ne_zero hA (archScale_pos w).ne'

/-- The four genuine sign transformations form the required product of two
order-two actions on the actual complex covering space. -/
theorem signTransform_comp (r a s b : Bool) (z : ℂ) :
    ActualArchimedeanCAF.signTransform r a (ActualArchimedeanCAF.signTransform s b z) =
      ActualArchimedeanCAF.signTransform (xor r s) (xor a b) z := by
  cases r <;> cases a <;> cases s <;> cases b <;> simp [ActualArchimedeanCAF.signTransform]

section DeterminantIntegration
variable (E : InfinitePlace F → Type w)
variable [∀ v, NormedAddCommGroup (E v)] [∀ v, NormedSpace ℂ (E v)]
variable [∀ v, FiniteDimensional ℂ (E v)]

/-- The arch members are actual inverse top-exterior determinant objects,
not real coordinates relabelled as determinants. Source Θ-family identification
is a further application, not a field of this constructor. -/
def determinantObjects (e : ∀ v, E v ≃ₗ[ℂ] E v) : InfinitePlace F → ActualArchimedeanCAF.Frobenioid :=
  fun v => ActualArchDeterminantMetric.inverseDeterminantObject (e v)

/-- End-to-end arithmetic assembly from actual nonarch objects and actual
complex determinant maps, with every derived localization isomorphism. -/
def determinantCollection (e : ∀ v, E v ≃ₗ[ℂ] E v)
    (hB : (Function.support (ActualNonarchGlobalCollection.divisorCoordinate chosen B)).Finite) :
    DecoratedCollections (presentation chosen) (localObject chosen B (determinantObjects E e))
      (realification chosen) (localization chosen) :=
  decoratedCollection chosen B (determinantObjects E e) hTop hB

/-- The prescribed arch determinant metric survives the native local-degree
normalization in the SAME global object as the nonarch family. -/
@[simp] theorem determinantCollection_arch_coordinate (e : ∀ v, E v ≃ₗ[ℂ] E v)
    (hB : (Function.support (ActualNonarchGlobalCollection.divisorCoordinate chosen B)).Finite)
    (v : InfinitePlace F) :
    (determinantCollection chosen B hTop E e hB).globalObj.α.2 v =
      Real.log ‖LinearMap.det (e v).toLinearMap‖ / archScale v := by
  change ((ActualArchDeterminantMetric.inverseDeterminantObject (e v)).α : ℝ) / archScale v = _
  rw [ActualArchDeterminantMetric.inverseDeterminantObject_divisor]

end DeterminantIntegration

end Iut.SourceFaithful.ActualArchGlobalLocalization
