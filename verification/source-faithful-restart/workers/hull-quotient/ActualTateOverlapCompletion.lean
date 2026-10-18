import ActualInitialThetaNodeOverlap
import Mathlib.RingTheory.AdicCompletion.RingHom

/-!
# Actual adic completion of the original Tate-node annulus overlap

The maps below act on the genuine p-adic quotient towers; the completed
branch is not replaced by its scalar coordinate or by a finite graph.
The resulting ring equivalence is arithmetic input for the formal overlap.
The LRS basic-open identification and source theta torsors are not asserted.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualTateOverlapCompletion

section AdicMaps
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable (p : ℕ)

/-- The actual rational-prime ideal, retained in each genuine coordinate ring. -/
def primeIdeal (R : Type u) [CommRing R] : Ideal R := Ideal.span {(p : R)}

/-- Every ring map preserves the rational-prime ideal and all of its powers. -/
theorem primeIdeal_pow_le (f : R →+* S) (n : ℕ) :
    (primeIdeal p R)^n ≤ ((primeIdeal p S)^n).comap f := by
  rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
  apply Ideal.pow_right_mono
  rw [primeIdeal,Ideal.map_span,Set.image_singleton,map_natCast]
  exact le_rfl

/-- The actual induced map on each p-adic infinitesimal thickening. -/
def levelMap (f : R →+* S) (n : ℕ) : R ⧸ (primeIdeal p R)^n →+* S ⧸ (primeIdeal p S)^n :=
  Ideal.quotientMap _ f (primeIdeal_pow_le p f n)

@[simp] theorem levelMap_mk (f : R →+* S) (n : ℕ) (x : R) :
    levelMap p f n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) := rfl

/-- The source coordinate maps intertwine the actual quotient-tower transition maps. -/
theorem levelMap_transition (f : R →+* S) {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow (primeIdeal p S) h).comp (levelMap p f n) =
      (levelMap p f m).comp (Ideal.Quotient.factorPow (primeIdeal p R) h) := by
  apply Ideal.Quotient.ringHom_ext
  ext x
  simp only [RingHom.comp_apply,levelMap_mk,Ideal.Quotient.factor_mk]

/-- The genuine coordinate map on p-adic completions, constructed on all quotient levels. -/
def map (f : R →+* S) : AdicCompletion (primeIdeal p R) R →+* AdicCompletion (primeIdeal p S) S :=
  AdicCompletion.liftRingHom (primeIdeal p S)
    (fun n => (levelMap p f n).comp (AdicCompletion.evalₐ (primeIdeal p R) n).toRingHom)
    (fun h => by
      rw [← RingHom.comp_assoc,levelMap_transition,RingHom.comp_assoc,
        AdicCompletion.factorPow_comp_evalₐ])

@[simp] theorem eval_map (f : R →+* S) (n : ℕ) (x : AdicCompletion (primeIdeal p R) R) :
    AdicCompletion.evalₐ (primeIdeal p S) n (map p f x) =
      levelMap p f n (AdicCompletion.evalₐ (primeIdeal p R) n x) :=
  by
    unfold map
    exact AdicCompletion.evalₐ_liftRingHom (primeIdeal p S)
      (fun n => (levelMap p f n).comp (AdicCompletion.evalₐ (primeIdeal p R) n).toRingHom)
      (fun h => by
        rw [← RingHom.comp_assoc,levelMap_transition,RingHom.comp_assoc,
          AdicCompletion.factorPow_comp_evalₐ]) n x

/-- The genuine completed coordinate map agrees with the source ring map. -/
@[simp] theorem map_of (f : R →+* S) (x : R) :
    map p f (AdicCompletion.of (primeIdeal p R) R x) =
      AdicCompletion.of (primeIdeal p S) S (f x) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [eval_map,AdicCompletion.evalₐ_of,levelMap_mk,AdicCompletion.evalₐ_of]

@[simp] theorem levelMap_id (n : ℕ) : levelMap p (RingHom.id R) n = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  ext x
  rfl

@[simp] theorem levelMap_comp (f : R →+* S) (g : S →+* T) (n : ℕ) :
    levelMap p (g.comp f) n = (levelMap p g n).comp (levelMap p f n) := by
  apply Ideal.Quotient.ringHom_ext
  ext x
  rfl

@[simp] theorem map_id : map p (RingHom.id R) = RingHom.id _ := by
  apply RingHom.ext
  intro x
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [eval_map,levelMap_id]
  rfl

@[simp] theorem map_comp (f : R →+* S) (g : S →+* T) :
    map p (g.comp f) = (map p g).comp (map p f) := by
  apply RingHom.ext
  intro x
  apply AdicCompletion.ext_evalₐ
  intro n
  simp only [eval_map,levelMap_comp,RingHom.comp_apply]

/-- True arithmetic equivalence of completed coordinate rings, including every thickening. -/
def congr (e : R ≃+* S) :
    AdicCompletion (primeIdeal p R) R ≃+* AdicCompletion (primeIdeal p S) S :=
  RingEquiv.ofRingHom (map p e.toRingHom) (map p e.symm.toRingHom)
    (by
      rw [← map_comp]
      have h : e.toRingHom.comp e.symm.toRingHom = RingHom.id S := by
        ext x
        exact e.apply_symm_apply x
      rw [h,map_id])
    (by
      rw [← map_comp]
      have h : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by
        ext x
        exact e.symm_apply_apply x
      rw [h,map_id])
end AdicMaps

open NumberField Iut.LocalConstruct
open ActualInitialThetaFormalNode ActualInitialThetaNodeOverlap
variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (htwo : Iut.TwoTorsionRational D)
variable (w : FinitePlace D.Kt) (hw : Iut.IsBadK D w)

/-- The actual completed Tate branch is equivalent to the actual completed Laurent annulus. -/
def branchCompletedEquiv :
    AdicCompletion (primeIdeal (residueChar w) (Branch D htwo w hw)) (Branch D htwo w hw) ≃+*
      AdicCompletion (primeIdeal (residueChar w) (AnnulusPolynomial D w)) (AnnulusPolynomial D w) :=
  congr (residueChar w) (branchEquiv D htwo w hw)

/-- The completed overlap keeps precisely the original node coordinate formula. -/
theorem branchCompletedEquiv_v :
    branchCompletedEquiv D htwo w hw
      (AdicCompletion.of _ (Branch D htwo w hw)
        (algebraMap (NodeRing D htwo w hw) (Branch D htwo w hw) (coordinate D htwo w hw 1))) =
      AdicCompletion.of _ (AnnulusPolynomial D w) (LaurentPolynomial.T 1) := by
  change map (residueChar w) (branchEquiv D htwo w hw).toRingHom _ = _
  rw [map_of]
  congr 1
  change branchMap D htwo w hw (algebraMap (NodeRing D htwo w hw) (Branch D htwo w hw) _) = _
  rw [branchMap,IsLocalization.Away.lift_eq,nodeMap_v]

/-- The annulus as an actual formal scheme over the original local integer ring. -/
def formalAnnulus : AlgebraicGeometry.FormalScheme.{u} :=
  formalCompletion (AnnulusPolynomial D w) (primeIdeal (residueChar w) (AnnulusPolynomial D w))
    (Submodule.fg_span_singleton _)

end Iut.SourceFaithful.ActualTateOverlapCompletion


-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualTateOverlapCompletion.primeIdeal
#print axioms Iut.SourceFaithful.ActualTateOverlapCompletion.primeIdeal_pow_le
#print axioms Iut.SourceFaithful.ActualTateOverlapCompletion.levelMap
#print axioms Iut.SourceFaithful.ActualTateOverlapCompletion.levelMap_mk
#print axioms Iut.SourceFaithful.ActualTateOverlapCompletion.levelMap_transition
#print axioms Iut.SourceFaithful.ActualTateOverlapCompletion.map
#print axioms Iut.SourceFaithful.ActualTateOverlapCompletion.eval_map
#print axioms Iut.SourceFaithful.ActualTateOverlapCompletion.map_of
#print axioms Iut.SourceFaithful.ActualTateOverlapCompletion.levelMap_id
#print axioms Iut.SourceFaithful.ActualTateOverlapCompletion.levelMap_comp
#print axioms Iut.SourceFaithful.ActualTateOverlapCompletion.map_id
#print axioms Iut.SourceFaithful.ActualTateOverlapCompletion.map_comp
#print axioms Iut.SourceFaithful.ActualTateOverlapCompletion.congr
#print axioms Iut.SourceFaithful.ActualTateOverlapCompletion.branchCompletedEquiv
#print axioms Iut.SourceFaithful.ActualTateOverlapCompletion.branchCompletedEquiv_v
#print axioms Iut.SourceFaithful.ActualTateOverlapCompletion.formalAnnulus
