import LocalAllLogDefiningFieldEquivalence
import ActualOriginalAllLogDiagramVerticesLogImages
import LocalFiniteReconstructionOrhd

/-!
# Native Galois reconstruction from the SAME original finite post-log-link

The input arrow has the actual LogFrobenioid as domain. The constructed
defining-field equivalence identifies that domain with its ORIGINAL native
Frobenioid on the same covers. Existing categorical reconstruction then
produces the Galois map, the base-cover correspondence, and the rational
function action TOGETHER from this arrow, including its genuine inner ambiguity.

No Galois map or field-equivariance square is assumed. This does not assert
that a general Frobenioid equivalence preserves addition: extracting the
field-bearing MLF-Galois reconstruction from this SAME source post-link is
still required for finiteInterpretation/finite_equivariant. No source arrow
inhabitant, horizontal Lambda, or Gate E conclusion is asserted here.
DRAFT: pending the root's serialized compiler check.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u

namespace Iut.SourceFaithful.LocalAllLogFinitePostLink

open CategoryTheory Iut.Frobenioid
open ActualTautologicalLogFrobenioid
open LocalAllLogDefiningFieldEquivalence

section Native

variable (p : ℕ) [Fact p.Prime] (L : NativeLogarithm p)
  (Kpre Ksucc : IntermediateField ℚ_[p] (PadicAlgCl p))
  [FiniteDimensional ℚ_[p] Kpre] [FiniteDimensional ℚ_[p] Ksucc]
  (Γ : AddSubgroup ℝ)
  (post : LogFrobenioid L Kpre Γ ≌ PAdicGalois.GFrob p Ksucc Γ)

/-- The chosen post-log-link on the original native Frobenioid. This keeps
the actual defining-field functor, rather than an unrelated equivalence. -/
def nativePostEquivalence : PAdicGalois.GFrob p Kpre Γ ≌ PAdicGalois.GFrob p Ksucc Γ :=
  (definingFieldEquivalence p L Kpre Γ).trans post

/-- The same chosen source arrow determines an actual continuous Galois map. -/
def postGalois : PAdicGalois.GK p Kpre ≃ₜ* PAdicGalois.GK p Ksucc :=
  Classical.choose (PAdicGalois.exists_galHom_compat_orhd
    (nativePostEquivalence p L Kpre Ksucc Γ post).functor)

/-- The original target elementary Frobenioid; only its notation is bundled. -/
abbrev targetElementary :=
  Model.toElem (constPhi (OrbitObj (PAdicGalois.GK p Ksucc)) Γ)
    (bGal (PAdicGalois.GK p Ksucc) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Ksucc) Γ)
    (divGal (PAdicGalois.GK p Ksucc) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Ksucc) Γ)

/-- At EVERY actual Galois cover, both its subgroup correspondence and its
rational-function action come from the SAME original post-arrow. The source
inner element is retained and not silently set to 1. -/
theorem postGalois_action (N : OpenNormalSubgroup (PAdicGalois.GK p Kpre)) (a : Γ) :
    let F := (nativePostEquivalence p L Kpre Ksucc Γ post).functor
    (F.obj (PAdicGalois.XN N a)).base.H =
      N.toSubgroup.map (postGalois p L Kpre Ksucc Γ post).toMonoidHom ∧
    ∃ τ : PAdicGalois.GK p Ksucc,
      ∀ (σ : PAdicGalois.GK p Kpre)
        (e : F.obj (PAdicGalois.XN N a) ⟶ F.obj (PAdicGalois.XN N a)),
        e ∈ Orhd (targetElementary p Ksucc Γ) (F.obj (PAdicGalois.XN N a)) →
        PAdicGalois.rfE
          (Model.conj (show Aut (F.obj (PAdicGalois.XN N a)) from
            Model.autEquiv F (PAdicGalois.XN N a) (PAdicGalois.galHom N a σ)) e) =
          (τ * postGalois p L Kpre Ksucc Γ post σ * τ⁻¹) • PAdicGalois.rfE e :=
  Classical.choose_spec (PAdicGalois.exists_galHom_compat_orhd
    (nativePostEquivalence p L Kpre Ksucc Γ post).functor) N a

end Native

section Source

open NumberField Iut.LocalConstruct
open ActualLocalFieldRealization
open ActualOriginalAllLogDiagramVerticesNative
open ActualOriginalAllLogDiagramVerticesPackets
open ActualOriginalAllLogDiagramVerticesLogImages

variable (h27 : AffOrbicurve.CanLift27.{u}) (S : Vertex h27) (j : Stages h27 S)
  (C : PredecessorCapsule h27 S j) (p : Nat.Primes) (a : Labels S.initial j)
  (w : ActualSourceDeterminantWeights.BaseFiber (F := Field h27 S) p)

local instance successorPrime : Fact (residueChar (S.initial.V.sectFin w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver (S.initial.V.sectFin_liesOver w.val)).trans w.property⟩

local instance predecessorPrime : Fact (residueChar (predecessorPlace h27 S j C a w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver
    ((C.predecessor a).initial.V.sectFin_liesOver (C.finitePlace a w.val))).trans
      ((C.finite_prime a w.val).trans w.property)⟩

local instance successorFinite : FiniteDimensional ℚ_[p] (SuccessorGround h27 S p w) :=
  completionImage_finite p (S.initial.V.sectFin w.val)

local instance predecessorFinite : FiniteDimensional ℚ_[p] (PredecessorGround h27 S j C p a w) :=
  completionImage_finite p (predecessorPlace h27 S j C a w.val)

/-- Exact local component TYPE of the original chosen post-log-link, retaining
the actual predecessor LogField/Frobenioid and the actual successor ground field.
No inhabitant is asserted for an arbitrary capsule. -/
abbrev FinitePostArrow :=
  LogFrobenioid ((C.predecessor a).nativeLog p)
    (PredecessorGround h27 S j C p a w) PAdicGalois.gammaQ ≌
  PAdicGalois.GFrob p (SuccessorGround h27 S p w) PAdicGalois.gammaQ

/-- The exact finiteGalois OUTPUT type of FieldInterpretation, derived rather
than assumed; its orientation is inverse to the original source post-arrow. -/
def finiteGalois (post : FinitePostArrow h27 S j C p a w) :
    ActualGaloisUnits.GK p (SuccessorGround h27 S p w) ≃ₜ*
      ActualGaloisUnits.GK p (PredecessorGround h27 S j C p a w) :=
  (postGalois p ((C.predecessor a).nativeLog p)
    (PredecessorGround h27 S j C p a w) (SuccessorGround h27 S p w)
    PAdicGalois.gammaQ post).symm

end Source

end Iut.SourceFaithful.LocalAllLogFinitePostLink

#print axioms Iut.SourceFaithful.LocalAllLogFinitePostLink.nativePostEquivalence
#print axioms Iut.SourceFaithful.LocalAllLogFinitePostLink.postGalois
#print axioms Iut.SourceFaithful.LocalAllLogFinitePostLink.postGalois_action
#print axioms Iut.SourceFaithful.LocalAllLogFinitePostLink.FinitePostArrow
#print axioms Iut.SourceFaithful.LocalAllLogFinitePostLink.finiteGalois
