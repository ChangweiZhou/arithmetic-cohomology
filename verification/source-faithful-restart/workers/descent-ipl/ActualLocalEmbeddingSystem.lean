import ActualLocalUnitSystem
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Algebra.Category.Grp.Basic

/-!
# Actual finite-local-field embeddings and their unit systems

Source: IUT II Definition 4.9(i), (iii), (iv), and the finite-extension
unit/Galois systems underlying its split-Kummer Frobenioids; FrdI Definition
1.1(ii), where rational functions are contravariant on the cover category.

The existing actual system retained inclusions and ambient Galois transport.
Here all K-algebra embeddings between its finite fields are retained. No
automorphism is collapsed to its action on valuation or on a trivial base.
The opposite of this field-embedding category is the direction used for
pullbacks on the associated covers. This file does not assert the comparison
with the full tempered/étale base or construct the global marked cQ3 object.
-/

noncomputable section

set_option maxHeartbeats 800000

namespace Iut.SourceFaithful.ActualLocalEmbeddingSystem

open ActualGaloisUnits ActualLocalUnitSystem CategoryTheory

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- Actual finite intermediate fields, with ALL embeddings as arrows. -/
structure Extension where
  field : FiniteExtension p K

instance : Category (Extension p K) where
  Hom E F := E.field.1 →ₐ[K] F.field.1
  id E := AlgHom.id K E.field.1
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {p K}

/-- Extend an actual field embedding to the fixed algebraic closure. This
choice is only used to prove norm/Galois statements, not to define transport. -/
def embeddingLift {E F : Extension p K} (f : E.field.1 →ₐ[K] F.field.1) : GK p K :=
  AlgEquiv.ofBijective (f.liftNormal (PadicAlgCl p))
    (AlgHom.normal_bijective K (PadicAlgCl p) (PadicAlgCl p) _)

theorem embeddingLift_apply {E F : Extension p K} (f : E.field.1 →ₐ[K] F.field.1) (x : E.field.1) :
    embeddingLift f (x : PadicAlgCl p) = (f x : PadicAlgCl p) :=
  f.liftNormal_commutes (PadicAlgCl p) x

/-- Every embedding preserves the genuine p-adic norm, by uniqueness on
the fixed algebraic closure. -/
theorem embedding_norm {E F : Extension p K} (f : E.field.1 →ₐ[K] F.field.1) (x : E.field.1) :
    ‖f x‖ = ‖x‖ := by
  change ‖(f x : PadicAlgCl p)‖ = ‖(x : PadicAlgCl p)‖
  rw [← embeddingLift_apply f x, norm_galois K]

theorem embedding_isometry {E F : Extension p K} (f : E.field.1 →ₐ[K] F.field.1) :
    Isometry (f : E.field.1 → F.field.1) := by
  apply Isometry.of_dist_eq
  intro x y
  simp only [dist_eq_norm, ← map_sub, embedding_norm]

/-- Recover the actual field unit at a finite stage, without changing its
embedding into the algebraic closure. -/
def fieldUnits (E : Extension p K) : StageUnits p K E.field →* E.field.1ˣ where
  toFun u :=
    { val := ⟨((u.1 : (PadicAlgCl p)ˣ) : PadicAlgCl p), u.2⟩
      inv := ⟨(((u.1 : (PadicAlgCl p)ˣ) : PadicAlgCl p))⁻¹,
        E.field.1.inv_mem u.2⟩
      val_inv := by apply Subtype.ext; exact mul_inv_cancel₀ (u.1 : (PadicAlgCl p)ˣ).ne_zero
      inv_val := by apply Subtype.ext; exact inv_mul_cancel₀ (u.1 : (PadicAlgCl p)ˣ).ne_zero }
  map_one' := by apply Units.ext; apply Subtype.ext; rfl
  map_mul' _ _ := by apply Units.ext; apply Subtype.ext; rfl

/-- The canonical map along an arbitrary field embedding. Its definition
uses the embedding itself, not a selected ambient Galois extension. -/
def unitMap {E F : Extension p K} (f : E.field.1 →ₐ[K] F.field.1) :
    StageUnits p K E.field →* StageUnits p K F.field where
  toFun u :=
    let v := Units.map (f : E.field.1 →* F.field.1) (fieldUnits E u)
    ⟨⟨Units.map (F.field.1.val : F.field.1 →* PadicAlgCl p) v, by
      change ‖f ((fieldUnits E u : E.field.1ˣ) : E.field.1)‖ = 1
      rw [embedding_norm]
      change ‖(((u.1 : (PadicAlgCl p)ˣ) : PadicAlgCl p))‖ = 1
      exact u.1.2⟩, (v : F.field.1).2⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext; apply Units.ext
    change (f ((fieldUnits E 1 : E.field.1ˣ) : E.field.1) : PadicAlgCl p) = 1
    simp
  map_mul' u v := by
    apply Subtype.ext; apply Subtype.ext; apply Units.ext
    change (f ((fieldUnits E (u * v) : E.field.1ˣ) : E.field.1) : PadicAlgCl p) =
      (f ((fieldUnits E u : E.field.1ˣ) : E.field.1) : PadicAlgCl p) *
        (f ((fieldUnits E v : E.field.1ˣ) : E.field.1) : PadicAlgCl p)
    simp

theorem unitMap_coe {E F : Extension p K} (f : E.field.1 →ₐ[K] F.field.1)
    (u : StageUnits p K E.field) :
    (((unitMap f u).1 : (PadicAlgCl p)ˣ) : PadicAlgCl p) =
      (f ((fieldUnits E u : E.field.1ˣ) : E.field.1) : PadicAlgCl p) := rfl

/-- The actual embedding transport equals ambient Galois transport on the
embedded units, for every extension of the field embedding. -/
theorem unitMap_galois {E F : Extension p K} (f : E.field.1 →ₐ[K] F.field.1)
    (σ : GK p K) (hσ : ∀ x : E.field.1, σ (x : PadicAlgCl p) = (f x : PadicAlgCl p))
    (u : StageUnits p K E.field) :
    unitEmbedding p K F.field (unitMap f u) = σ • unitEmbedding p K E.field u := by
  apply Subtype.ext
  apply Units.ext
  change (f ((fieldUnits E u : E.field.1ˣ) : E.field.1) : PadicAlgCl p) =
    σ (((u.1 : (PadicAlgCl p)ˣ) : PadicAlgCl p))
  exact (hσ ((fieldUnits E u : E.field.1ˣ) : E.field.1)).symm

theorem unitMap_injective {E F : Extension p K}
    (f : E.field.1 →ₐ[K] F.field.1) : Function.Injective (unitMap f) := by
  intro u v h
  apply unitEmbedding_injective p K E.field
  apply (MulAction.injective (embeddingLift f))
  change embeddingLift f • unitEmbedding p K E.field u =
    embeddingLift f • unitEmbedding p K E.field v
  rw [← unitMap_galois f (embeddingLift f) (embeddingLift_apply f),
    ← unitMap_galois f (embeddingLift f) (embeddingLift_apply f), h]

theorem unitMap_continuous {E F : Extension p K}
    (f : E.field.1 →ₐ[K] F.field.1) : Continuous (unitMap f) := by
  have h : (fun u : StageUnits p K E.field => (unitMap f u).1) =
      fun u : StageUnits p K E.field => embeddingLift f • u.1 := by
    funext u
    exact unitMap_galois f (embeddingLift f) (embeddingLift_apply f) u
  have hc : Continuous (fun u : StageUnits p K E.field => (unitMap f u).1) := by
    rw [h]
    exact (units_galois_continuous p K (embeddingLift f)).comp continuous_subtype_val
  exact hc.subtype_mk _

theorem unitMap_id (E : Extension p K) (u : StageUnits p K E.field) :
    unitMap (AlgHom.id K E.field.1) u = u := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  rfl

theorem unitMap_comp {E F L : Extension p K}
    (f : E.field.1 →ₐ[K] F.field.1) (g : F.field.1 →ₐ[K] L.field.1)
    (u : StageUnits p K E.field) : unitMap (g.comp f) u = unitMap g (unitMap f u) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  rfl

/-- Restriction to the old inclusion system is literal, not an unrelated
choice of stage transport. -/
theorem unitMap_inclusion {E F : Extension p K} (h : E.field.1 ≤ F.field.1)
    (u : StageUnits p K E.field) :
    unitMap (E := E) (F := F) (IntermediateField.inclusion h) u = unitTransition p K h u := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  rfl

/-- Arbitrary field embeddings preserve exactly the finite stage's full
torsion subgroup. No extra invariant classes are postulated. -/
theorem torsion_comap_unitMap {E F : Extension p K}
    (f : E.field.1 →ₐ[K] F.field.1) :
    (CommGroup.torsion (StageUnits p K F.field)).comap (unitMap f) =
      CommGroup.torsion (StageUnits p K E.field) := by
  ext u
  exact (unitMap_injective f).isOfFinOrder_iff

/-- The actual continuous torsion-quotient transport along every embedding. -/
def quotientMap {E F : Extension p K} (f : E.field.1 →ₐ[K] F.field.1) :
    StageQuotient p K E.field →* StageQuotient p K F.field :=
  QuotientGroup.map _ _ (unitMap f) (CommGroup.le_comap_torsion _)

@[simp] theorem quotientMap_mk {E F : Extension p K}
    (f : E.field.1 →ₐ[K] F.field.1) (u : StageUnits p K E.field) :
    quotientMap f (stageQuotientMap p K E.field u) =
      stageQuotientMap p K F.field (unitMap f u) := rfl

theorem quotientMap_continuous {E F : Extension p K}
    (f : E.field.1 →ₐ[K] F.field.1) : Continuous (quotientMap f) := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp (unitMap_continuous f)

theorem quotientMap_injective {E F : Extension p K}
    (f : E.field.1 →ₐ[K] F.field.1) : Function.Injective (quotientMap f) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  rw [quotientMap, QuotientGroup.ker_map, torsion_comap_unitMap]
  exact QuotientGroup.map_mk'_self _

@[simp] theorem quotientMap_id (E : Extension p K) (x : StageQuotient p K E.field) :
    quotientMap (AlgHom.id K E.field.1) x = x := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    change stageQuotientMap p K E.field (unitMap (AlgHom.id K E.field.1) u) =
      stageQuotientMap p K E.field u
    rw [unitMap_id]

@[simp] theorem quotientMap_comp {E F L : Extension p K}
    (f : E.field.1 →ₐ[K] F.field.1) (g : F.field.1 →ₐ[K] L.field.1)
    (x : StageQuotient p K E.field) :
    quotientMap (g.comp f) x = quotientMap g (quotientMap f x) := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    change stageQuotientMap p K L.field (unitMap (g.comp f) u) =
      stageQuotientMap p K L.field (unitMap g (unitMap f u))
    rw [unitMap_comp]

theorem quotientMap_inclusion {E F : Extension p K} (h : E.field.1 ≤ F.field.1)
    (x : StageQuotient p K E.field) :
    quotientMap (E := E) (F := F) (IntermediateField.inclusion h) x = transition p K h x := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    change stageQuotientMap p K F.field (unitMap (E := E) (F := F) (IntermediateField.inclusion h) u) =
      stageQuotientMap p K F.field (unitTransition p K h u)
    rw [unitMap_inclusion]

theorem quotientMap_galois {E F : Extension p K} (f : E.field.1 →ₐ[K] F.field.1)
    (σ : GK p K) (hσ : ∀ x : E.field.1, σ (x : PadicAlgCl p) = (f x : PadicAlgCl p))
    (x : StageQuotient p K E.field) :
    quotientEmbedding p K F.field (quotientMap f x) =
      σ • quotientEmbedding p K E.field x := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    change ActualGaloisUnits.quotientMap p (unitEmbedding p K F.field (unitMap f u)) =
      σ • ActualGaloisUnits.quotientMap p (unitEmbedding p K E.field u)
    rw [unitMap_galois f σ hσ, ActualGaloisUnits.quotientMap_equivariant]

/-- The whole actual unit system is a functor on all finite-field embeddings. -/
def unitFunctor : Extension p K ⥤ CommGrpCat where
  obj E := CommGrpCat.of (StageUnits p K E.field)
  map f := CommGrpCat.ofHom (unitMap f)
  map_id E := by
    apply CommGrpCat.hom_ext; apply MonoidHom.ext; intro u
    exact unitMap_id E u
  map_comp f g := by
    apply CommGrpCat.hom_ext; apply MonoidHom.ext; intro u
    exact unitMap_comp f g u

/-- The torsion-quotient system is functorial BEFORE any numerical invariant. -/
def quotientFunctor : Extension p K ⥤ CommGrpCat where
  obj E := CommGrpCat.of (StageQuotient p K E.field)
  map f := CommGrpCat.ofHom (quotientMap f)
  map_id E := by
    apply CommGrpCat.hom_ext; apply MonoidHom.ext; intro u
    exact quotientMap_id E u
  map_comp f g := by
    apply CommGrpCat.hom_ext; apply MonoidHom.ext; intro u
    exact quotientMap_comp f g u

/-- Taking roots-of-unity quotients is natural on the entire actual system. -/
def torsionQuotientNatTrans : unitFunctor (p := p) (K := K) ⟶ quotientFunctor where
  app E := CommGrpCat.ofHom (stageQuotientMap p K E.field)
  naturality := by
    intro E F f
    apply CommGrpCat.hom_ext; apply MonoidHom.ext; intro u
    rfl

/-- Actual field-valued rational functions on the same finite-extension
system. These are entire multiplicative field groups, not valuations. -/
def rationalFunctionMap {E F : Extension p K} (f : E.field.1 →ₐ[K] F.field.1) :
    E.field.1ˣ →* F.field.1ˣ := Units.map f.toMonoidHom

def rationalFunctionFunctor : Extension p K ⥤ CommGrpCat where
  obj E := CommGrpCat.of E.field.1ˣ
  map f := CommGrpCat.ofHom (rationalFunctionMap f)
  map_id E := by
    apply CommGrpCat.hom_ext; apply MonoidHom.ext; intro u
    apply Units.ext
    rfl
  map_comp f g := by
    apply CommGrpCat.hom_ext; apply MonoidHom.ext; intro u
    apply Units.ext
    rfl

/-- Retaining actual rational functions distinguishes every base embedding,
including different automorphisms of the same finite extension. -/
instance rationalFunctionFunctor_faithful :
    (rationalFunctionFunctor (p := p) (K := K)).Faithful where
  map_injective := by
    intro E F f g h
    apply AlgHom.ext
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have he := congrArg (fun k : CommGrpCat.of E.field.1ˣ ⟶ CommGrpCat.of F.field.1ˣ =>
        ((k.hom (Units.mk0 x hx) : F.field.1ˣ) : F.field.1)) h
      exact he

/-- The actual field unit recovered from a transported unit is precisely
its field-embedding image. -/
theorem fieldUnits_natural {E F : Extension p K} (f : E.field.1 →ₐ[K] F.field.1)
    (u : StageUnits p K E.field) :
    fieldUnits F (unitMap f u) = Units.map (f : E.field.1 →* F.field.1) (fieldUnits E u) := by
  apply Units.ext
  apply Subtype.ext
  rfl

/-- Norm-one units sit naturally in the actual rational-function system. -/
def unitRationalNatTrans : unitFunctor (p := p) (K := K) ⟶ rationalFunctionFunctor where
  app E := CommGrpCat.ofHom (fieldUnits E)
  naturality := by
    intro E F f
    apply CommGrpCat.hom_ext; apply MonoidHom.ext; intro u
    exact fieldUnits_natural f u

theorem rationalFunctionMap_continuous {E F : Extension p K}
    (f : E.field.1 →ₐ[K] F.field.1) : Continuous (rationalFunctionMap f) :=
  Units.continuous_map (embedding_isometry f).continuous

theorem fieldUnits_injective (E : Extension p K) : Function.Injective (fieldUnits E) := by
  intro u v h
  apply Subtype.ext; apply Subtype.ext; apply Units.ext
  exact congrArg (fun x : E.field.1ˣ => ((x : E.field.1) : PadicAlgCl p)) h

/-- The native base-field element is retained as an actual unit, separately
from its numerical valuation. -/
def baseUnit (E : Extension p K) (q : Kˣ) : E.field.1ˣ :=
  Units.map (algebraMap K E.field.1) q

theorem baseUnit_natural {E F : Extension p K} (f : E.field.1 →ₐ[K] F.field.1)
    (q : Kˣ) : rationalFunctionMap f (baseUnit E q) = baseUnit F q := by
  apply Units.ext
  exact f.commutes (q : K)

/-- Actual field rational functions modulo their own full roots of unity. -/
abbrev RationalModTorsion (E : Extension p K) :=
  E.field.1ˣ ⧸ CommGroup.torsion E.field.1ˣ

def rationalQuotientMap {E F : Extension p K} (f : E.field.1 →ₐ[K] F.field.1) :
    RationalModTorsion E →* RationalModTorsion F :=
  QuotientGroup.map _ _ (rationalFunctionMap f) (CommGroup.le_comap_torsion _)

theorem rationalQuotientMap_continuous {E F : Extension p K}
    (f : E.field.1 →ₐ[K] F.field.1) : Continuous (rationalQuotientMap f) := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp (rationalFunctionMap_continuous f)

/-- Images of any two actual n-th roots of the same fixed base element
differ by an actual n-th root of unity. In the IUT application n is 2ℓ. -/
theorem root_transport_torsion {E F : Extension p K} (f : E.field.1 →ₐ[K] F.field.1)
    (n : ℕ) (hn : 0 < n) (q : Kˣ) (r : E.field.1ˣ) (s : F.field.1ˣ)
    (hr : r ^ n = baseUnit E q) (hs : s ^ n = baseUnit F q) :
    rationalFunctionMap f r / s ∈ CommGroup.torsion F.field.1ˣ := by
  rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  refine ⟨n, hn, ?_⟩
  rw [div_pow, ← map_pow, hr, baseUnit_natural, hs, div_self']

/-- The root marking is preserved along every finite-field embedding in
the full roots-of-unity quotient, without choosing compatible root lifts. -/
theorem root_transport_quotient {E F : Extension p K} (f : E.field.1 →ₐ[K] F.field.1)
    (n : ℕ) (hn : 0 < n) (q : Kˣ) (r : E.field.1ˣ) (s : F.field.1ˣ)
    (hr : r ^ n = baseUnit E q) (hs : s ^ n = baseUnit F q) :
    rationalQuotientMap f (QuotientGroup.mk r) = (QuotientGroup.mk s : RationalModTorsion F) := by
  change (QuotientGroup.mk (rationalFunctionMap f r) : RationalModTorsion F) = QuotientGroup.mk s
  rw [QuotientGroup.eq_iff_div_mem]
  exact root_transport_torsion f n hn q r s hr hs

end Iut.SourceFaithful.ActualLocalEmbeddingSystem
