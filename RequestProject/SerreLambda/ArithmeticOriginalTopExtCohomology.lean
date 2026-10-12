module

public import RequestProject.SerreLambda.ArithmeticOriginalTopExtSerreDeterminant
public import RequestProject.SerreLambda.CommonCechH0Naturality
public import RequestProject.SerreLambda.CommonCechH1Naturality

/-!
# Actual original sheaf H0/H1 of the Yoneda-Ext Serre coefficient target

The original S4 smart Čech complex is C0 → Z1, with exactly
  H0 = kernel and H1 = FULL COKERNEL (including torsion).
The preceding original Ext coefficient comparison has a strict
inverse BEFORE taking homology; it was induced by the actual global
module-SHEAF isomorphism on the SAME embedded arithmetic curve.

Here we move all the way to the original derived sheaf cohomology
  HR(f, F, 0) and HR(f, F, 1),
not just finite-model ranks or a proposed H1 dimension match.
The first equivalence comes from the genuine H0 kernel bijection;
the second comes from the full H1 cokernel bijection. The independent
S4 `commonCechTruncationH0/H1` maps identify these with original
sheaf cohomology, and original H0 naturality identifies our map
with the ACTUAL induced sheaf-cohomology morphism.

This addresses the algebraic/cohomological transport of the chosen
embedding's original Yoneda Ext Serre target. It does NOT establish
the analytic GAGA equivalence or identify the original algebraic
residue trace with the analytic oriented integral. It does NOT
construct the general-genus Mumford section or Quillen isometry.

Source candidates only: no compilation or axiom audit was run.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh

namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The ORIGINAL full two-term Čech kernel isomorphism induced by
the actual global geometric Ext/omega sheaf map. The inverse comes
from the ORIGINAL inverse morphism and is not selected on H0. -/
def arithmeticOriginalTopExtSerreCechH0Equiv :
    TwoTermH0 (commonCechTruncation C.toProjectiveFlatRelativeCurve
      (arithmeticSerreTarget C L hL)) ≃ₗ[𝓞 K]
    TwoTermH0 (commonCechTruncation C.toProjectiveFlatRelativeCurve
      (arithmeticOriginalTopExtSerreTarget C hL)) :=
  LinearEquiv.ofBijective
    (arithmeticOriginalTopExtSerreCechComparison C L hL).H0map
    (arithmeticOriginalTopExtSerreCechComparison_isQuasiIso C L hL).1

/-- The ORIGINAL full two-term Čech cokernel isomorphism, including
the torsion part of H1. Neither a harmonic H1 carrier nor a dimension
count is substituted for the actual algebraic quotient. -/
def arithmeticOriginalTopExtSerreCechH1Equiv :
    TwoTermH1 (commonCechTruncation C.toProjectiveFlatRelativeCurve
      (arithmeticSerreTarget C L hL)) ≃ₗ[𝓞 K]
    TwoTermH1 (commonCechTruncation C.toProjectiveFlatRelativeCurve
      (arithmeticOriginalTopExtSerreTarget C hL)) :=
  LinearEquiv.ofBijective
    (arithmeticOriginalTopExtSerreCechComparison C L hL).H1map
    (arithmeticOriginalTopExtSerreCechComparison_isQuasiIso C L hL).2

/-- ACTUAL original derived sheaf H0, transported through the old
S4 Čech-to-sheaf equivalences and the new original geometric
Yoneda-Ext coefficient map. This is not a separate H0 isomorphism
hypothesis or a `finrank` assertion. -/
def arithmeticOriginalTopExtSerreSheafH0Equiv :
    HR (baseHom C.f) (arithmeticSerreTarget C L hL) 0 ≃ₗ[𝓞 K]
    HR (baseHom C.f) (arithmeticOriginalTopExtSerreTarget C hL) 0 :=
  ((commonCechTruncationH0 C.toProjectiveFlatRelativeCurve
    (arithmeticSerreTarget C L hL)).symm.trans
    (arithmeticOriginalTopExtSerreCechH0Equiv C L hL)).trans
      (commonCechTruncationH0 C.toProjectiveFlatRelativeCurve
        (arithmeticOriginalTopExtSerreTarget C hL))

/-- ACTUAL derived sheaf H1, through the original full Čech cokernel
and its S4 sheaf-cohomology comparison. The map identifies true
cohomology modules over O_K, including finite torsion. -/
def arithmeticOriginalTopExtSerreSheafH1Equiv :
    HR (baseHom C.f) (arithmeticSerreTarget C L hL) 1 ≃ₗ[𝓞 K]
    HR (baseHom C.f) (arithmeticOriginalTopExtSerreTarget C hL) 1 :=
  ((commonCechTruncationH1 C.toProjectiveFlatRelativeCurve
    (arithmeticSerreTarget C L hL)
    (arithmeticSerreTarget_locallyRankOne C L hL)).symm.trans
    (arithmeticOriginalTopExtSerreCechH1Equiv C L hL)).trans
      (commonCechTruncationH1 C.toProjectiveFlatRelativeCurve
        (arithmeticOriginalTopExtSerreTarget C hL)
        (arithmeticOriginalTopExtSerreTarget_locallyRankOne C hL))

/-- Crucially, the H0 isomorphism above is LITERALLY the original
sheaf-cohomology map induced by the original geometric
Yoneda-Ext/omegaAdj sheaf isomorphism, via the independently checked
Čech-to-sheaf naturality theorem. No `hGaga` or chosen trace is used. -/
theorem arithmeticOriginalTopExtSerreSheafH0Equiv_eq_originalMap
    (x : HR (baseHom C.f) (arithmeticSerreTarget C L hL) 0) :
    arithmeticOriginalTopExtSerreSheafH0Equiv C L hL x =
      ArithCoh.TwistGeneration.cohomologyLinearMap (baseHom C.f)
        (arithmeticOriginalTopExtSerreTargetIso C hL).hom 0 x := by
  change commonCechTruncationH0 C.toProjectiveFlatRelativeCurve
      (arithmeticOriginalTopExtSerreTarget C hL)
      ((arithmeticOriginalTopExtSerreCechComparison C L hL).H0map
        ((commonCechTruncationH0 C.toProjectiveFlatRelativeCurve
          (arithmeticSerreTarget C L hL)).symm x)) = _
  rw [commonCechTruncationH0_naturality]
  rw [LinearEquiv.apply_symm_apply]


/-- The NEW Ext/omegaAdj H1 equivalence agrees with the actual
derived sheaf-cohomology map of the ORIGINAL geometric SHEAF
isomorphism, including the complete torsion cokernel.

Unlike the earlier standalone `H1` linear equivalence, this proves
that the map is *the one induced by the original sheaf morphism*
on all H1 classes. The proof uses the literal original Cech
extension-class naturality, not a comparison-square hypothesis. -/
theorem arithmeticOriginalTopExtSerreSheafH1Equiv_eq_originalMap
    (x : HR (baseHom C.f) (arithmeticSerreTarget C L hL) 1) :
    arithmeticOriginalTopExtSerreSheafH1Equiv C L hL x =
      ArithCoh.TwistGeneration.cohomologyLinearMap (baseHom C.f)
        (arithmeticOriginalTopExtSerreTargetIso C hL).hom 1 x := by
  change commonCechTruncationH1 C.toProjectiveFlatRelativeCurve
      (arithmeticOriginalTopExtSerreTarget C hL)
      (arithmeticOriginalTopExtSerreTarget_locallyRankOne C hL)
      ((arithmeticOriginalTopExtSerreCechComparison C L hL).H1map
        ((commonCechTruncationH1 C.toProjectiveFlatRelativeCurve
          (arithmeticSerreTarget C L hL)
          (arithmeticSerreTarget_locallyRankOne C L hL)).symm x)) = _
  rw [commonCechTruncationH1_naturality C.toProjectiveFlatRelativeCurve
    (arithmeticOriginalTopExtSerreTargetIso C hL).hom
    (arithmeticSerreTarget_locallyRankOne C L hL)
    (arithmeticOriginalTopExtSerreTarget_locallyRankOne C hL)]
  rw [LinearEquiv.apply_symm_apply]

end ArithCoh.SerreLambda
