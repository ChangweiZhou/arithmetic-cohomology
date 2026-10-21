import LocalAllLogGroundField

/-!
# The actual local degree is forced by the same predecessor field-output

The native logarithmic ground field is defined as a subfield of the real
unit-perfection LogField. Its defining analytic field interpretation identifies
it with the actual predecessor completion image. Composing that defining map
with the restriction derived in LocalAllLogGroundField gives an actual
Qp-algebra equivalence between the two original local fields. Equality of
local Qp degrees is therefore a theorem, not another source or normalization
premise. No original generator or marked q section is rescaled here.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.LocalAllLogGroundDegree
open NumberField Iut.LocalConstruct
open ActualTautologicalLogFrobenioid
open ActualOriginalAllLogDiagramVerticesNative
open ActualOriginalAllLogDiagramVerticesPackets
open ActualOriginalAllLogDiagramVerticesLogImages
open LocalAllLogNormedInterpretation LocalAllLogGroundField

variable (h27 : AffOrbicurve.CanLift27.{u}) (S : Vertex h27) (j : Stages h27 S)
  (C : PredecessorCapsule h27 S j) (I : FieldInterpretation h27 S j C)
  (p : Nat.Primes) (a : Labels S.initial j)
  (w : ActualSourceDeterminantWeights.BaseFiber (F := Field h27 S) p)

local notation "Ksrc" => SuccessorGround h27 S p w
local notation "Kpre" => PredecessorGround h27 S j C p a w

/-- Actual selected local field equivalence; neither endpoint is a new copy. -/
def groundFieldEquiv : Ksrc ≃ₐ[ℚ_[p]] Kpre :=
  (groundLogEquiv h27 S j C I p a w).trans (localLogAlgEquiv p ((C.predecessor a).nativeLog p) Kpre)

@[simp] theorem groundFieldEquiv_value (x : Ksrc) :
    ((groundFieldEquiv h27 S j C I p a w x : Kpre) : PadicAlgCl p) =
      logFieldEquiv ((C.predecessor a).nativeLog p) (I.finiteInterpretation p a w (x : PadicAlgCl p)) := rfl

/-- The actual spectral norms are retained by the derived ground-field map. -/
theorem groundFieldEquiv_norm (x : Ksrc) :
    ‖groundFieldEquiv h27 S j C I p a w x‖ = ‖x‖ :=
  interpretation_norm p ((C.predecessor a).nativeLog p) (I.finiteInterpretation p a w) x

theorem groundFieldEquiv_isometry : Isometry (groundFieldEquiv h27 S j C I p a w) :=
  AddMonoidHomClass.isometry_of_norm _ (groundFieldEquiv_norm h27 S j C I p a w)

include I in
/-- Equality of the original local Qp degrees is DERIVED from the genuine
Galois/field-output compatibility, rather than asserted in the source signature. -/
theorem localDegree_eq :
    Module.finrank ℚ_[p] Ksrc = Module.finrank ℚ_[p] Kpre :=
  (groundFieldEquiv h27 S j C I p a w).toLinearEquiv.finrank_eq

end Iut.SourceFaithful.LocalAllLogGroundDegree
