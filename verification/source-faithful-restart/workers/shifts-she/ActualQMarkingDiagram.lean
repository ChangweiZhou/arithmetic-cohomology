import ActualNativeQMonoid
import ActualLocalEmbeddingSystem

/-!
# Actual finite-field q-root markings and the ambient Galois/mu diagram

Source: IUT II Definition4.9(i),(iii),(iv),(viii), and IUT III
Remark3.9.4(iv): the local q-generator/root-of-unity marking is retained
BEFORE a numerical invariant is taken. The source normalization is N=2*l.

The objects are actual finite intermediate fields in the fixed algebraic
closure, all K-algebra embeddings, actual field-valued roots of a fixed
base-field parameter, and actual full torsion quotients of field units.
Nothing is replaced by a scalar or an anonymous prime-strip interface.

This file integrates the actual finite embedding system and the actual
native q-monoid. Each stage's mu quotient embeds faithfully in the actual
ambient field-unit mu quotient. Every ambient Galois lift of a field
embedding gives the same commutative square on that stage. Actual choices
of normalized roots give the same ambient marking, and all embeddings
preserve that marking in the full mu quotient.

Scope: a genuine LOCAL marked arithmetic diagram. It is not the full
local-global cQ3 quotient, a realization of logarithmic conjugate ring
structures, or a proof of synchronized log shifts/SHE/Corollary3.12.
Integer Galois iterates below are not log-link shifts.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualQMarkingDiagram

open ActualGaloisUnits ActualNativeQMonoid ActualLocalEmbeddingSystem
open CategoryTheory

variable {p : ℕ} [Fact p.Prime]
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

/-- The actual field-unit embedding of a finite stage into the closure. -/
def stageAmbientUnits (E : Extension p K) : E.field.1ˣ →* (PadicAlgCl p)ˣ :=
  Units.map E.field.1.val.toMonoidHom

theorem stageAmbientUnits_injective (E : Extension p K) :
    Function.Injective (stageAmbientUnits E) := by
  intro x y h
  apply Units.ext
  apply Subtype.ext
  exact congrArg (fun z : (PadicAlgCl p)ˣ => (z : PadicAlgCl p)) h

theorem stageAmbientUnits_continuous (E : Extension p K) :
    Continuous (stageAmbientUnits E) :=
  Units.continuous_map continuous_subtype_val

/-- No extra torsion is killed by the actual stage embedding. -/
theorem torsion_comap_stageAmbient (E : Extension p K) :
    (CommGroup.torsion (PadicAlgCl p)ˣ).comap (stageAmbientUnits E) =
      CommGroup.torsion E.field.1ˣ := by
  ext u
  exact (stageAmbientUnits_injective E).isOfFinOrder_iff

/-- The actual finite-stage full mu quotient embeds in the ambient one. -/
def ambientEmbedding (E : Extension p K) :
    RationalModTorsion E →* AmbientMuQuotient p :=
  QuotientGroup.map _ _ (stageAmbientUnits E) (CommGroup.le_comap_torsion _)

@[simp] theorem ambientEmbedding_mk (E : Extension p K) (u : E.field.1ˣ) :
    ambientEmbedding E (QuotientGroup.mk u) = ambientMuMap p (stageAmbientUnits E u) := rfl

theorem ambientEmbedding_injective (E : Extension p K) :
    Function.Injective (ambientEmbedding E) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  rw [ambientEmbedding, QuotientGroup.ker_map, torsion_comap_stageAmbient]
  exact QuotientGroup.map_mk'_self _

theorem ambientEmbedding_continuous (E : Extension p K) :
    Continuous (ambientEmbedding E) := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp (stageAmbientUnits_continuous E)

/-- Every actual Galois lift of the given finite-field embedding gives the
same square on the full field-unit mu quotients. -/
theorem galois_ambient_square {E F : Extension p K}
    (f : E.field.1 →ₐ[K] F.field.1) (σ : GK p K)
    (hσ : ∀ x : E.field.1, σ (x : PadicAlgCl p) = (f x : PadicAlgCl p))
    (x : RationalModTorsion E) :
    ambientEmbedding F (rationalQuotientMap f x) =
      ambientMuGalois p K σ (ambientEmbedding E x) := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    change ambientMuMap p (stageAmbientUnits F (rationalFunctionMap f u)) =
      ambientMuMap p (ambientGalois p K σ (stageAmbientUnits E u))
    congr 1
    apply Units.ext
    exact (hσ (u : E.field.1)).symm

/-- No selected extension to the algebraic closure enters the marked stage
transport: two such lifts agree on the embedded stage quotient. -/
theorem ambient_square_lift_independent {E F : Extension p K}
    (f : E.field.1 →ₐ[K] F.field.1) (σ τ : GK p K)
    (hσ : ∀ x : E.field.1, σ (x : PadicAlgCl p) = (f x : PadicAlgCl p))
    (hτ : ∀ x : E.field.1, τ (x : PadicAlgCl p) = (f x : PadicAlgCl p))
    (x : RationalModTorsion E) :
    ambientMuGalois p K σ (ambientEmbedding E x) =
      ambientMuGalois p K τ (ambientEmbedding E x) := by
  rw [← galois_ambient_square f σ hσ, ← galois_ambient_square f τ hτ]

/-- The base-field normalization is literally the same actual field unit
after the stage embedding. -/
theorem stageAmbient_baseUnit (E : Extension p K) (Q : Kˣ) :
    stageAmbientUnits E (baseUnit E Q) = Units.map (algebraMap K (PadicAlgCl p)) Q := by
  apply Units.ext
  exact (IsScalarTower.algebraMap_apply K E.field.1 (PadicAlgCl p) (Q : K)).symm

theorem ambient_root_equation (E : Extension p K) (N : ℕ) (Q : Kˣ)
    (r : E.field.1ˣ) (hr : r ^ N = baseUnit E Q) :
    ((stageAmbientUnits E r : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ N =
      algebraMap K (PadicAlgCl p) (Q : K) := by
  have h := congrArg (fun z : E.field.1ˣ =>
    ((stageAmbientUnits E z : (PadicAlgCl p)ˣ) : PadicAlgCl p)) hr
  rw [map_pow, Units.val_pow_eq_pow_val, stageAmbient_baseUnit] at h
  exact h

/-- Actual root markings from ANY two finite fields, without even choosing
an embedding between them, represent the same ambient mu class. -/
theorem normalized_marking_independent (E F : Extension p K)
    (N : ℕ) (hN : 0 < N) (Q : Kˣ) (r : E.field.1ˣ) (s : F.field.1ˣ)
    (hr : r ^ N = baseUnit E Q) (hs : s ^ N = baseUnit F Q) :
    ambientEmbedding E (QuotientGroup.mk r) =
      ambientEmbedding F (QuotientGroup.mk s) := by
  rw [ambientEmbedding_mk, ambientEmbedding_mk]
  apply normalized_root_mu_eq p N hN
  exact (ambient_root_equation E N Q r hr).trans (ambient_root_equation F N Q s hs).symm

/-- The particular local marking is fixed in the ambient mu quotient by
every genuine Galois automorphism, while its full unit data remain present. -/
theorem normalized_marking_galois (E : Extension p K)
    (N : ℕ) (hN : 0 < N) (Q : Kˣ) (r : E.field.1ˣ)
    (hr : r ^ N = baseUnit E Q) (σ : GK p K) :
    ambientMuGalois p K σ (ambientEmbedding E (QuotientGroup.mk r)) =
      ambientEmbedding E (QuotientGroup.mk r) := by
  have h := native_pilot_mu_fixed p (stageAmbientUnits E r) K N hN Q
    (ambient_root_equation E N Q r hr) σ
  simpa only [qMuMap_pilotGenerator, ambientEmbedding_mk] using h

/-- The actual normalized q-root objects over finite fields. This is a
concrete arithmetic category, not an anonymous BPS replacement. -/
structure NormalizedRootStage (N : ℕ) (Q : Kˣ) where
  extension : Extension p K
  root : extension.field.1ˣ
  root_pow : root ^ N = baseUnit extension Q

instance normalizedRootStageCategory (N : ℕ) (Q : Kˣ) :
    Category (NormalizedRootStage (p := p) N Q) where
  Hom X Y := X.extension.field.1 →ₐ[K] Y.extension.field.1
  id X := AlgHom.id K X.extension.field.1
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def forgetRootStage (N : ℕ) (Q : Kˣ) :
    NormalizedRootStage (p := p) N Q ⥤ Extension p K where
  obj X := X.extension
  map f := f

/-- All embeddings preserve the actual normalized root mark in the full
mu quotient. Neither compatible root choices nor compatible Galois lifts
are new hypotheses of this statement. -/
theorem marked_embedding_commutes (N : ℕ) (hN : 0 < N) (Q : Kˣ)
    {X Y : NormalizedRootStage (p := p) N Q} (f : X ⟶ Y) :
    rationalQuotientMap f (QuotientGroup.mk X.root) =
      (QuotientGroup.mk Y.root : RationalModTorsion Y.extension) :=
  root_transport_quotient f N hN Q X.root Y.root X.root_pow Y.root_pow

/-- A concrete finite marked realization: choose the genuine normalized
root in the algebraic closure and adjoin precisely that actual element.
Integrality proves that this is an actual finite extension of K. -/
def adjoinRootStage (N : ℕ) (hN : 0 < N) (Q : Kˣ) :
    NormalizedRootStage (p := p) N Q := by
  let q0 := chosenNativePilotRoot p K N hN Q
  let E := IntermediateField.adjoin K {(q0 : PadicAlgCl p)}
  have hi : IsIntegral K (q0 : PadicAlgCl p) :=
    (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) (q0 : PadicAlgCl p)).tower_top
  let F : ActualLocalUnitSystem.FiniteExtension p K :=
    ⟨E, IntermediateField.adjoin.finiteDimensional hi⟩
  let r : Eˣ := Units.mk0
    ⟨(q0 : PadicAlgCl p), IntermediateField.mem_adjoin_simple_self K _⟩
    (by intro hz; exact q0.ne_zero (congrArg Subtype.val hz))
  refine { extension := ⟨F⟩, root := r, root_pow := ?_ }
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  apply Subtype.ext
  exact chosenNativePilotRoot_spec p K N hN Q

/-- The actual normalized marked stage category is inhabited for every
positive normalization order and genuine nonzero base parameter. -/
theorem normalizedRootStage_nonempty (N : ℕ) (hN : 0 < N) (Q : Kˣ) :
    Nonempty (NormalizedRootStage (p := p) N Q) := ⟨adjoinRootStage N hN Q⟩

end Iut.SourceFaithful.ActualQMarkingDiagram
