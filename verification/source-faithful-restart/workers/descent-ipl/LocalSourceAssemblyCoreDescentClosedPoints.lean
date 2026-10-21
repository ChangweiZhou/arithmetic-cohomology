import ActualOriginalAllLogDiagramVerticesCoric
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Ideal.GoingUp

/-!+# Original core descent preserves closed strictly-critical points

The actual initial number field is finite over its actual field of moduli.
Consequently the EXISTING descended-core coordinate map is integral. Every
original native global closed point therefore contracts to a closed point on
the SAME descended core. The carried exact stabilizer comparison then preserves
strict criticality. Closedness is derived, not added as a new source input.

This is the number-field descent step after the separate genuine native local
hemi-core ramification comparison. No assumption of a completed global-local
critical-point diagram is made. UNVERIFIED; no owner compiler launched.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyCoreDescentClosedPoints

open NumberField Iut.Anabelian
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open scoped TensorProduct

section TensorIntegral
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra.IsIntegral R A]

private def tensorRight : B →+* A ⊗[R] B :=
  (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom

/-- Integrality of the actual right inclusion follows by tensor transposition;
no competing B-algebra structure is installed on A tensor B. -/
theorem tensorRight_isIntegral : (tensorRight (R := R) (A := A) (B := B)).IsIntegral := by
  let e := Algebra.TensorProduct.comm R A B
  have hc : e.symm.toRingHom.comp (algebraMap B (B ⊗[R] A)) =
      tensorRight (R := R) (A := A) (B := B) := by
    ext b
    rfl
  intro z
  have hi : (algebraMap B (B ⊗[R] A)).IsIntegralElem (e z) :=
    Algebra.IsIntegral.isIntegral (R := B) (e z)
  have h := hi.map e.symm.toRingHom
  rw [hc] at h
  change (tensorRight (R := R) (A := A) (B := B)).IsIntegralElem (e.symm (e z)) at h
  rw [AlgEquiv.symm_apply_apply] at h
  exact h

end TensorIntegral

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D)
include h27

/-- The SAME core descent map is integral because the ORIGINAL constant-field
extension D.F/WholeFieldD is a finite extension of number fields. -/
theorem coordinate_isIntegral : (coordinate h27 D S).toRingHom.IsIntegral := by
  letI : Algebra.IsIntegral (WholeField D) D.F := Algebra.IsIntegral.of_finite (WholeField D) D.F
  have hright := tensorRight_isIntegral (R := WholeField D) (A := D.F) (B := S.core.A)
  have hbase : S.baseChange.toRingHom.IsIntegral :=
    RingHom.IsIntegral.of_finite (RingHom.Finite.of_surjective _ S.baseChange.surjective)
  exact RingHom.IsIntegral.trans _ _ hright hbase

/-- Native global closed points cannot acquire a generic contraction in the
SAME original descended core; the number-field finiteness rules this out. -/
theorem coordinate_closedPoint (q : Ideal (nativeCore h27 D).A) [q.IsMaximal] :
    (q.comap (coordinate h27 D S).toRingHom).IsMaximal :=
  Ideal.isMaximal_comap_of_isIntegral_of_isMaximal'
    (coordinate h27 D S).toRingHom (coordinate_isIntegral h27 D S) q

/-- Original root-stack multiplicities and derived closedness jointly retain
strict criticality under the ACTUAL core-descent map. -/
theorem coordinate_strictCritical (q : Ideal (nativeCore h27 D).A) [hq : q.IsMaximal]
    (hcrit : (nativeCore h27 D).mult q ≠ 1) :
    (q.comap (coordinate h27 D S).toRingHom).IsMaximal ∧
      S.core.mult (q.comap (coordinate h27 D S).toRingHom) ≠ 1 := by
  refine ⟨coordinate_closedPoint h27 D S q, ?_⟩
  have he := S.multiplicities q hq
  change (nativeCore h27 D).mult q =
    S.core.mult (q.comap (coordinate h27 D S).toRingHom) at he
  exact fun h => hcrit (he.trans h)

end Iut.SourceFaithful.LocalSourceAssemblyCoreDescentClosedPoints

#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreDescentClosedPoints.tensorRight_isIntegral
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreDescentClosedPoints.coordinate_isIntegral
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreDescentClosedPoints.coordinate_closedPoint
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreDescentClosedPoints.coordinate_strictCritical
