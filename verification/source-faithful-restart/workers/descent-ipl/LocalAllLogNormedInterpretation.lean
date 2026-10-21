import ActualOriginalAllLogDiagramVerticesLogImages

/-!
# Valuation and true unit-domain compatibility of the chosen log-field interpretation

This is one derived arithmetic component of the genuine predecessor log-link.
A `FieldInterpretation` already supplies a Qp-algebra equivalence from the
successor closure to the actual predecessor unit-perfection field. Its norm,
valuation and unit-domain preservation are proved here, rather than added as
new input fields. The field map is not the nonlinear partial logarithm.
The whole preceding strip, Psi localization, original Lambda and Gate E remain
separate obligations. No all-integer diagram or source-link witness is asserted.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.LocalAllLogNormedInterpretation
open NumberField Iut.LocalConstruct Iut.Frobenioid
open ActualGaloisUnits ActualTautologicalLogFrobenioid
open ActualOriginalAllLogDiagramVerticesNative
open ActualOriginalAllLogDiagramVerticesPackets
open ActualOriginalAllLogDiagramVerticesFields
open ActualOriginalAllLogDiagramVerticesLogImages

section Native
variable (p : Nat.Primes) (L : NativeLogarithm p)

/-- Every Qp-algebra interpretation into this actual logarithmic field is
isometric, by uniqueness of the spectral norm on the algebraic closure. -/
theorem interpretation_norm (e : PadicAlgCl p ≃ₐ[ℚ_[p]] LogField L)
    (x : PadicAlgCl p) : ‖e x‖ = ‖x‖ := by
  let f : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p :=
    e.trans (closureLogEquiv p L)
  change ‖f x‖ = ‖x‖
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv f x).symm

/-- In particular, continuity of this field-output component needs no new
source hypothesis or independently chosen topology. -/
theorem interpretation_isometry (e : PadicAlgCl p ≃ₐ[ℚ_[p]] LogField L) :
    Isometry e :=
  AddMonoidHomClass.isometry_of_norm e (interpretation_norm p L e)

theorem interpretation_inverse_norm (e : PadicAlgCl p ≃ₐ[ℚ_[p]] LogField L)
    (y : LogField L) : ‖e.symm y‖ = ‖y‖ := by
  have h := interpretation_norm p L e (e.symm y)
  rw [e.apply_symm_apply] at h
  exact h.symm

/-- Actual topological field equivalence for the same selected interpretation.
This does not assert the separate strict ind-topology of an entire source packet. -/
def interpretationHomeomorph (e : PadicAlgCl p ≃ₐ[ℚ_[p]] LogField L) :
    PadicAlgCl p ≃ₜ LogField L where
  toEquiv := e.toEquiv
  continuous_toFun := (interpretation_isometry p L e).continuous
  continuous_invFun :=
    (AddMonoidHomClass.isometry_of_norm e.symm (interpretation_inverse_norm p L e)).continuous

/-- The actual native rational-function valuation is unchanged. -/
theorem interpretation_ord (e : PadicAlgCl p ≃ₐ[ℚ_[p]] LogField L)
    (x : (PadicAlgCl p)ˣ) :
    logOrd L (Additive.ofMul (Units.mapEquiv e.toMulEquiv x)) =
      PAdicGalois.ord p (Additive.ofMul x) := by
  change -Real.logb p ‖logFieldEquiv L (e (x : PadicAlgCl p))‖ =
    -Real.logb p ‖(x : PadicAlgCl p)‖
  exact congrArg (fun r : ℝ => -Real.logb p r) (interpretation_norm p L e x)

/-- All actual Kummer roots retain their valuation scaling; no chosen root
or q rescaling is inserted by the predecessor field interpretation. -/
theorem interpretation_root_ord (e : PadicAlgCl p ≃ₐ[ℚ_[p]] LogField L)
    (n : ℕ) (r x : (PadicAlgCl p)ˣ) (hr : r ^ n = x) :
    n • logOrd L (Additive.ofMul (Units.mapEquiv e.toMulEquiv r)) =
      PAdicGalois.ord p (Additive.ofMul x) := by
  rw [interpretation_ord]
  rw [← map_nsmul]
  change PAdicGalois.ord p (Additive.ofMul (r ^ n)) = _
  rw [hr]

/-- Every positive-order actual root has exactly the source's raw unit
status. This is a statement about the full root fiber, before its own mu quotient. -/
theorem interpretation_root_unit_iff (e : PadicAlgCl p ≃ₐ[ℚ_[p]] LogField L)
    (n : ℕ) (hn : n ≠ 0) (r x : PadicAlgCl p) (hr : r ^ n = x) :
    ‖e r‖ = 1 ↔ ‖x‖ = 1 := by
  rw [interpretation_norm, ← hr, norm_pow]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg r) hn).symm

/-- The raw unit domain, before any torsion quotient, is exactly retained. -/
theorem interpretation_unit_iff (e : PadicAlgCl p ≃ₐ[ℚ_[p]] LogField L)
    (x : PadicAlgCl p) : ‖e x‖ = 1 ↔ ‖x‖ = 1 := by
  rw [interpretation_norm]

/-- The next genuine unit-domain test in the log field is an actual test,
not a freely imposed admissibility field. -/
theorem interpretation_integral_iff (e : PadicAlgCl p ≃ₐ[ℚ_[p]] LogField L)
    (x : PadicAlgCl p) : ‖e x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [interpretation_norm]
end Native

section Source
variable (h27 : AffOrbicurve.CanLift27.{u}) (S : Vertex h27) (j : Stages h27 S)
  (C : PredecessorCapsule h27 S j) (I : FieldInterpretation h27 S j C)

local instance successorPrime (p : Nat.Primes)
    (w : ActualSourceDeterminantWeights.BaseFiber (F := Field h27 S) p) :
    Fact (residueChar (S.initial.V.sectFin w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver (S.initial.V.sectFin_liesOver w.val)).trans w.property⟩

/-- Norm preservation for EVERY actual label, rational prime and selected place. -/
theorem finiteInterpretation_norm (p : Nat.Primes) (a : Labels S.initial j)
    (w : ActualSourceDeterminantWeights.BaseFiber (F := Field h27 S) p)
    (x : PadicAlgCl p) : ‖I.finiteInterpretation p a w x‖ = ‖x‖ :=
  interpretation_norm p ((C.predecessor a).nativeLog p) (I.finiteInterpretation p a w) x

/-- All genuine global rational functions retain their actual local norm;
this is the field-output map, not a pointwise logarithm of a nonunit. -/
theorem finiteWholeValue_norm (p : Nat.Primes) (a : Labels S.initial j)
    (w : ActualSourceDeterminantWeights.BaseFiber (F := Field h27 S) p)
    (x : Field h27 S) :
    ‖finiteWholeValue h27 S j C I p a w x‖ =
      ‖(ActualLocalFieldRealization.completionEmbedding p (S.initial.V.sectFin w.val))
        (finiteValue S.initial w.val x)‖ :=
  finiteInterpretation_norm h27 S j C I p a w _

/-- In particular, the predecessor field-output has exactly the genuine
successor raw unit domain on the whole source field. -/
theorem finiteWholeValue_unit_iff (p : Nat.Primes) (a : Labels S.initial j)
    (w : ActualSourceDeterminantWeights.BaseFiber (F := Field h27 S) p)
    (x : Field h27 S) :
    ‖finiteWholeValue h27 S j C I p a w x‖ = 1 ↔
      ‖(ActualLocalFieldRealization.completionEmbedding p (S.initial.V.sectFin w.val))
        (finiteValue S.initial w.val x)‖ = 1 := by
  rw [finiteWholeValue_norm]
end Source
end Iut.SourceFaithful.LocalAllLogNormedInterpretation
