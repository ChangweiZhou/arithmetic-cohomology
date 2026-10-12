module

public import RequestProject.SerreLambda.ArithmeticOriginalTopExtGeometricTrace

/-!
# Geometric original Yoneda top-Ext residue-trace homotopy normalization

The geometric source/target are the ORIGINAL finite S4/S6 projective
models. We already have the original S6 residue trace and its
geometrically constructed trace inverse; the new Ext-based target
is obtained from a genuine SHEAF isomorphism, transported through
the actual S4 smart-Cech map and finite-projective lift.

The two target model maps use the ORIGINAL forward/inverse
coefficient SHEAF morphisms. Their compositions are chain
homotopic to the identity via:
  (i) original strict Cech two-sided inverse identities;
  (ii) independently proved `modelComparisonAlong_comp`;
  (iii) `modelComparisonAlong_id` (the finite model comparison
      of the identity, with its actual S4 augmentation homotopy).

Hence the new forward geometric trace and original new target
inverse also compose homotopically to the identity in the
original dual Hodge finite model. The original geometric S6
trace-inverse homotopy, rather than a chosen scalar or
non-geometric pairing, closes the last step.

No identification with another projective embedding, analytic GAGA,
Quillen metric or general Mumford section. Uncompiled source only.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The true inverse sheaf-coefficient map, lifted to an actual
map of the original finite-projective S4 target models. -/
def arithmeticOriginalTopExtSerreTargetModelMapBack :
    TwoTermHom (originalTopExtTraceNewTargetModel C L hL).d
      (originalTopExtTraceOldTargetModel C L hL).d :=
  modelComparisonAlong
    (originalTopExtTraceNewTargetModel C L hL)
    (originalTopExtTraceOldTargetModel C L hL)
    (arithmeticOriginalTopExtSerreCechComparisonInverse C L hL)

/-- The lift of the original inverse sheaf map is a quasi-isomorphism. -/
theorem arithmeticOriginalTopExtSerreTargetModelMapBack_isQuasiIso :
    IsQuasiIso (arithmeticOriginalTopExtSerreTargetModelMapBack C L hL) :=
  modelComparisonAlong_isQuasiIso
    (originalTopExtTraceNewTargetModel C L hL)
    (originalTopExtTraceOldTargetModel C L hL)
    (arithmeticOriginalTopExtSerreCechComparisonInverse C L hL)
    (commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve
      (arithmeticOriginalTopExtSerreTargetIso C hL).symm)

/-- The two target comparison maps genuinely cancel as a
CHAIN HOMOTOPY in the OLD original S6 target finite model,
not merely as isomorphisms on H0/H1 or in Pic O_K. -/
theorem arithmeticOriginalTopExtTargetModelHomotopy_left :
    Nonempty (TwoTermHomotopy
      ((arithmeticOriginalTopExtSerreTargetModelMapBack C L hL).comp
        (arithmeticOriginalTopExtSerreTargetModelMap C L hL))
      (TwoTermHom.id (originalTopExtTraceOldTargetModel C L hL).d)) := by
  let Q := originalTopExtTraceOldTargetModel C L hL
  let T := originalTopExtTraceNewTargetModel C L hL
  let e := arithmeticOriginalTopExtSerreCechComparison C L hL
  let e' := arithmeticOriginalTopExtSerreCechComparisonInverse C L hL
  have H := (modelComparisonAlong_comp Q T Q e e').some
  rw [arithmeticOriginalTopExtSerreCechComparison_leftInverse C L hL] at H
  exact ⟨H.trans (modelComparisonAlong_id Q).some.symm⟩

/-- The inverse-then-forward normalization also holds on the
NEW original Ext target model: both source and target Cech maps
come from the SAME original sheaf isomorphism. -/
theorem arithmeticOriginalTopExtTargetModelHomotopy_right :
    Nonempty (TwoTermHomotopy
      ((arithmeticOriginalTopExtSerreTargetModelMap C L hL).comp
        (arithmeticOriginalTopExtSerreTargetModelMapBack C L hL))
      (TwoTermHom.id (originalTopExtTraceNewTargetModel C L hL).d)) := by
  let Q := originalTopExtTraceOldTargetModel C L hL
  let T := originalTopExtTraceNewTargetModel C L hL
  let e := arithmeticOriginalTopExtSerreCechComparison C L hL
  let e' := arithmeticOriginalTopExtSerreCechComparisonInverse C L hL
  have H := (modelComparisonAlong_comp T Q T e' e).some
  rw [arithmeticOriginalTopExtSerreCechComparison_rightInverse C L hL] at H
  exact ⟨H.trans (modelComparisonAlong_id T).some.symm⟩

/-- The original geometric S6 residue trace has an actual
homotopy inverse after transporting BOTH arrows to the genuine
original Yoneda top-Ext coefficient finite model.
The homotopy comes from the unchanged geometric trace roof,
plus the established original S4 model comparison homotopies.
It is NOT an independent trace equation or a scalar identity. -/
theorem arithmeticOriginalTopExtGeometricTrace_inverse_homotopy :
    Nonempty (TwoTermHomotopy
      ((arithmeticOriginalTopExtGeometricModelTrace C L hL).comp
        (arithmeticOriginalTopExtGeometricModelInverse C L hL))
      (TwoTermHom.id (DRR.dualD (originalTopExtTraceSourceModel C L hL).d))) := by
  let P := originalTopExtTraceSourceModel C L hL
  let Q := originalTopExtTraceOldTargetModel C L hL
  let T := originalTopExtTraceNewTargetModel C L hL
  let oldTrace := arithmeticSerreGeometricModelTrace C L hL P Q
  let oldInv := arithmeticSerreGeometricModelInverse C L hL P Q
  let a := arithmeticOriginalTopExtSerreTargetModelMap C L hL
  let b := arithmeticOriginalTopExtSerreTargetModelMapBack C L hL
  have H := (arithmeticOriginalTopExtTargetModelHomotopy_left C L hL).some
  have Hcomp := (H.compRight oldInv).compLeft oldTrace
  have Hold := arithmeticSerreGeometricModelInverse_homotopy C L hL P Q
  have hEq :
      (arithmeticOriginalTopExtGeometricModelTrace C L hL).comp
        (arithmeticOriginalTopExtGeometricModelInverse C L hL) =
      oldTrace.comp ((b.comp a).comp oldInv) := by
    apply TwoTermHom.ext' <;>
      simp only [TwoTermHom.comp_f0, TwoTermHom.comp_f1,
        LinearMap.comp_assoc]
  have Hid : oldTrace.comp ((TwoTermHom.id Q.d).comp oldInv) =
      oldTrace.comp oldInv := by
    apply TwoTermHom.ext' <;>
      simp only [TwoTermHom.comp_f0, TwoTermHom.comp_f1,
        TwoTermHom.id_f0, TwoTermHom.id_f1, LinearMap.id_comp]
  rw [hEq]
  refine ⟨?_⟩
  exact (Hid ▸ Hcomp).trans Hold

end ArithCoh.SerreLambda
