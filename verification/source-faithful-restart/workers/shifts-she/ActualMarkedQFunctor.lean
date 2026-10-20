import ActualQFrobenioidMarking

/-!
# The actual locally marked q diagram before numerical operations

Objects are the actual finite normalized-root fields. Their arrows here
are ALL arrows between their actual G_K fixing-subgroup orbits, as required
by the local Galois Frobenioid base. The faithful base functor retains every
such arrow. This differs from the field-embedding direction used in the
other finite-field diagram; no scalar or trivial-base substitute is used.

The genuine q-divisor objects, trivial objects and the actual principal
q-function trivializations form a natural diagram in the OWN-stage mu
Frobenioid. The compatibility is proved from the actual normalized root
equations. Whiskering with actual source realification gives its actual
native local numerical interpretation, while retaining the full base.
This is not the global cQ3/HDD/log-link diagram.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Iut.SourceFaithful.ActualMarkedQFunctor

open Iut.Frobenioid CategoryTheory
open ActualQMarkingDiagram ActualQFrobenioidMarking ActualGaloisMuFrobenioid
open ActualLocalRealification ActualLocalMuRealification

variable {p : ℕ} [Fact p.Prime]
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

/-- Actual root-field objects, with their actual orbit-base arrows below. -/
structure RootOrbitObj (N : ℕ) (Q : Kˣ) where
  stage : NormalizedRootStage (p := p) N Q

instance rootOrbitCategory (N : ℕ) (Q : Kˣ) : Category (RootOrbitObj (p := p) N Q) where
  Hom A B := rootOrbit A.stage ⟶ rootOrbit B.stage
  id A := 𝟙 (rootOrbit A.stage)
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

/-- No actual cover-base arrow is discarded or identified. -/
def rootBaseFunctor (N : ℕ) (Q : Kˣ) :
    RootOrbitObj (p := p) N Q ⥤ OrbitObj (PAdicGalois.GK p K) where
  obj A := rootOrbit A.stage
  map f := f

instance rootBaseFunctor_faithful (N : ℕ) (Q : Kˣ) :
    (rootBaseFunctor (p := p) N Q).Faithful where
  map_injective h := h

/-- The actual zero-divisor local objects, still over their full orbit base. -/
def trivialFunctor (N : ℕ) (Q : Kˣ) :
    RootOrbitObj (p := p) N Q ⥤ ActualFrobMu p K PAdicGalois.gammaQ where
  obj A := ⟨rootOrbit A.stage, 0⟩
  map {A B} f :=
    Model.mk1 f 0 (gammaCone PAdicGalois.gammaQ).zero_mem 0 (by
      change (0 : PAdicGalois.gammaQ) + 0 = 0 +
        (divGalMu (PAdicGalois.GK p K) (PAdicGalois.ord p)
          (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ).app _ 0
      rw [map_zero])
  map_id A := by
    apply Model.hom_ext <;> rfl
  map_comp f g := by
    apply Model.hom_ext <;> try rfl
    · change (0 : PAdicGalois.gammaQ) = 0 + (1 : ℕ) • 0
      simp only [smul_zero, add_zero]
    · change (0 : (actualBMu p K PAdicGalois.gammaQ).obj _) =
        (actualBMu p K PAdicGalois.gammaQ).pb f 0 + (1 : ℕ) • 0
      rw [map_zero, smul_zero, add_zero]

/-- Genuine marked q-divisor objects, with linear base transport. -/
def pilotFunctor (N : ℕ) (hN : 0 < N) (Q : Kˣ) :
    RootOrbitObj (p := p) N Q ⥤ ActualFrobMu p K PAdicGalois.gammaQ where
  obj A := ⟨rootOrbit A.stage, rootDivisor A.stage⟩
  map {A B} f :=
    Model.mk1 f 0 (gammaCone PAdicGalois.gammaQ).zero_mem 0 (by
      change rootDivisor A.stage + 0 = rootDivisor B.stage +
        (divGalMu (PAdicGalois.GK p K) (PAdicGalois.ord p)
          (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ).app _ 0
      rw [map_zero, add_zero, add_zero, rootDivisor_independent hN A.stage B.stage])
  map_id A := by
    apply Model.hom_ext <;> rfl
  map_comp f g := by
    apply Model.hom_ext <;> try rfl
    · change (0 : PAdicGalois.gammaQ) = 0 + (1 : ℕ) • 0
      simp only [smul_zero, add_zero]
    · change (0 : (actualBMu p K PAdicGalois.gammaQ).obj _) =
        (actualBMu p K PAdicGalois.gammaQ).pb f 0 + (1 : ℕ) • 0
      rw [map_zero, smul_zero, add_zero]

/-- The actual q-function trivializations form a natural transformation.
This square is proved in the actual mu Frobenioid before realification. -/
def markedTrivialization (N : ℕ) (hN : 0 < N) (Q : Kˣ) :
    pilotFunctor N hN Q ⟶ trivialFunctor (p := p) N Q where
  app A := (actualQuotientFunctor p K PAdicGalois.gammaQ).map (pilotTrivialization A.stage)
  naturality {A B} f := by
    apply Model.hom_ext
    · rfl
    · rfl
    · change (0 : PAdicGalois.gammaQ) + (1 : ℕ) • 0 = 0 + (1 : ℕ) • 0
      rfl
    · dsimp only [pilotFunctor, trivialFunctor]
      change (actualBMu p K PAdicGalois.gammaQ).pb f (rootMu B.stage) + (1 : ℕ) • 0 =
        (actualBMu p K PAdicGalois.gammaQ).pb (𝟙 _) 0 + (1 : ℕ) • rootMu A.stage
      rw [rootMu_pullback hN A.stage B.stage f, map_zero, smul_zero, add_zero,
        one_smul, zero_add]

/-- Every actual Galois-base object remains the same after the marked map. -/
@[simp] theorem pilotFunctor_base (N : ℕ) (hN : 0 < N) (Q : Kˣ)
    (A : RootOrbitObj (p := p) N Q) :
    ((pilotFunctor N hN Q).obj A).base = rootOrbit A.stage := rfl

/-- Every actual Galois-base arrow remains the same in the pilot diagram. -/
@[simp] theorem pilotFunctor_map_base (N : ℕ) (hN : 0 < N) (Q : Kˣ)
    {A B : RootOrbitObj (p := p) N Q} (f : A ⟶ B) :
    ((pilotFunctor N hN Q).map f).base = f := rfl

/-- The natural marked component is the particular normalized q class. -/
@[simp] theorem markedTrivialization_function (N : ℕ) (hN : 0 < N) (Q : Kˣ)
    (A : RootOrbitObj (p := p) N Q) :
    ((markedTrivialization N hN Q).app A).u = rootMu A.stage := rfl

/-- Actual source realification of the entire local marked pilot diagram. -/
def realifiedPilotFunctor (N : ℕ) (hN : 0 < N) (Q : Kˣ) :
    RootOrbitObj (p := p) N Q ⥤ Realified p K :=
  pilotFunctor N hN Q ⋙ muRealify p K PAdicGalois.gammaQ

/-- Its numerical divisor is computed from the particular actual q root. -/
@[simp] theorem realifiedPilotFunctor_divisor (N : ℕ) (hN : 0 < N) (Q : Kˣ)
    (A : RootOrbitObj (p := p) N Q) :
    ((((realifiedPilotFunctor N hN Q).obj A).α : (⊤ : AddSubgroup ℝ)) : ℝ) =
      rootDivisor A.stage := rfl

/-- Realification still retains every actual Galois-base arrow. -/
@[simp] theorem realifiedPilotFunctor_map_base (N : ℕ) (hN : 0 < N) (Q : Kˣ)
    {A B : RootOrbitObj (p := p) N Q} (f : A ⟶ B) :
    ((realifiedPilotFunctor N hN Q).map f).base = f := rfl

/-- The root-field orbit diagram is actually inhabited (not an empty
compatibility assertion), by adjoining the actual selected normalized root. -/
def chosenRootOrbit (N : ℕ) (hN : 0 < N) (Q : Kˣ) : RootOrbitObj (p := p) N Q :=
  ⟨adjoinRootStage N hN Q⟩

/-- An actual normalized-root field cover of an arbitrary original orbit,
including the actual fixing-subgroup inclusion that induces the cover. -/
structure MarkedCoverStage (N : ℕ) (Q : Kˣ) (A : OrbitObj (PAdicGalois.GK p K)) where
  stage : NormalizedRootStage (p := p) N Q
  fixing_le : (rootOrbit stage).H ≤ A.H

/-- Every original orbit admits an actual marked cover: intersect its open
subgroup with the genuine chosen root field's open fixing subgroup, then
take the actual finite fixed field. No objects are dropped from the base. -/
def markedCoverStage (N : ℕ) (hN : 0 < N) (Q : Kˣ)
    (A : OrbitObj (PAdicGalois.GK p K)) : MarkedCoverStage N Q A := by
  let X := adjoinRootStage (p := p) N hN Q
  let H := A.H ⊓ (rootOrbit X).H
  have hH : IsOpen (H : Set (PAdicGalois.GK p K)) := A.isOpen.inter (rootOrbit X).isOpen
  let E := ActualLocalUnitSystem.openFixedStage p K H hH
  let q := ActualQMarkingDiagram.stageAmbientUnits X.extension X.root
  have hq : (q : PadicAlgCl p) ∈ E.1 := by
    change (q : PadicAlgCl p) ∈ IntermediateField.fixedField H
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff X.extension.field.1 σ).mp hσ.2
      ((X.root : X.extension.field.1) : PadicAlgCl p) (X.root : X.extension.field.1).property
  let r : E.1ˣ := Units.mk0 ⟨(q : PadicAlgCl p), hq⟩ (by
    intro hz
    exact q.ne_zero (congrArg Subtype.val hz))
  let Y : NormalizedRootStage (p := p) N Q :=
    { extension := ⟨E⟩
      root := r
      root_pow := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val]
        apply Subtype.ext
        exact ambient_root_equation X.extension N Q X.root X.root_pow }
  refine ⟨Y, ?_⟩
  change (IntermediateField.fixedField H).fixingSubgroup ≤ A.H
  rw [InfiniteGalois.fixingSubgroup_fixedField
    (⟨H, H.isClosed_of_isOpen hH⟩ : ClosedSubgroup (PAdicGalois.GK p K))]
  exact inf_le_left

/-- The genuine G-equivariant orbit cover induced by that subgroup inclusion. -/
def markedCover (N : ℕ) (hN : 0 < N) (Q : Kˣ)
    (A : OrbitObj (PAdicGalois.GK p K)) :
    rootOrbit (markedCoverStage N hN Q A).stage ⟶ A :=
  pointHom _ A (QuotientGroup.mk 1) (by
    intro σ hσ
    change σ • (QuotientGroup.mk 1 : PAdicGalois.GK p K ⧸ A.H) = QuotientGroup.mk 1
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    exact mk_eq_one_iff.mpr ((markedCoverStage N hN Q A).fixing_le hσ))

/-- These actual marked covers are surjective on the original orbit. This
is coverage, with no false claim that all-embedding categories are filtered. -/
theorem markedCover_surjective (N : ℕ) (hN : 0 < N) (Q : Kˣ)
    (A : OrbitObj (PAdicGalois.GK p K)) :
    Function.Surjective (markedCover N hN Q A).toFun := OrbitHom.surjective _

end Iut.SourceFaithful.ActualMarkedQFunctor
