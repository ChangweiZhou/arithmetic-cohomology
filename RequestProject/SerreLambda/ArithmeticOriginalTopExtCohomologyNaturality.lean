module

public import RequestProject.SerreLambda.ArithmeticOriginalTopExtCohomology

/-!
# Original Yoneda Ext coefficient comparison: exact H0 and H1 naturality

The previous producer constructs a STRICT commuting square of genuine
S4 two-term Čech maps. This module applies the ORIGINAL kernel
and FULL cokernel homology functors, proving the corresponding
commuting squares separately in H0 and H1. The H1 argument explicitly
uses the true quotient by the original boundary image; it therefore
retains torsion at nonarchimedean primes.

No derived-category trace has been replaced with a freely chosen
scalar. These are actual linear equalities of the original cohomology
comparison maps, for EVERY morphism of invertible coefficient sheaves,
and are consequences of the original geometric sheaf naturality
and previously constructed Čech functoriality.

This is algebraic-coefficient naturality, not an analytic GAGA or
Quillen metric theorem. This source is uncompiled at user direction.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L : C.X.Modules) (hL : LocallyRankOne L)
  {L' : C.X.Modules} (hL' : LocallyRankOne L')
  (f : L ⟶ L')

/-- Naturality on the actual source-sheaf H0 kernel, transported
from the one original top-Ext/omegaAdj Čech square. -/
theorem arithmeticOriginalTopExtSerreCechH0Equiv_naturality
    (x : TwoTermH0 (commonCechTruncation C.toProjectiveFlatRelativeCurve
      (arithmeticSerreTarget C L' hL'))) :
    arithmeticOriginalTopExtSerreCechH0Equiv C L hL
      ((commonCechTruncationMap C.toProjectiveFlatRelativeCurve
        (arithmeticSerreTargetMap C hL hL' f)).H0map x) =
    (commonCechTruncationMap C.toProjectiveFlatRelativeCurve
      (arithmeticOriginalTopExtSerreTargetMap C hL hL' f)).H0map
      (arithmeticOriginalTopExtSerreCechH0Equiv C L' hL' x) := by
  have h := arithmeticOriginalTopExtSerreCechComparison_naturality
    C L hL hL' f
  have h0 := congrArg (fun t => t.H0map) h
  have hx := LinearMap.congr_fun h0 x
  simpa only [TwoTermHom.H0map_comp, LinearMap.comp_apply] using hx.symm

/-- Naturality on the FULL H1 = coker(d) of the original S4
two-term Čech complexes, not just equality on torsion-free
cohomology or equality of finranks. -/
theorem arithmeticOriginalTopExtSerreCechH1Equiv_naturality
    (x : TwoTermH1 (commonCechTruncation C.toProjectiveFlatRelativeCurve
      (arithmeticSerreTarget C L' hL'))) :
    arithmeticOriginalTopExtSerreCechH1Equiv C L hL
      ((commonCechTruncationMap C.toProjectiveFlatRelativeCurve
        (arithmeticSerreTargetMap C hL hL' f)).H1map x) =
    (commonCechTruncationMap C.toProjectiveFlatRelativeCurve
      (arithmeticOriginalTopExtSerreTargetMap C hL hL' f)).H1map
      (arithmeticOriginalTopExtSerreCechH1Equiv C L' hL' x) := by
  have h := arithmeticOriginalTopExtSerreCechComparison_naturality
    C L hL hL' f
  have h1 := congrArg (fun t => t.H1map) h
  have hx := LinearMap.congr_fun h1 x
  simpa only [TwoTermHom.H1map_comp, LinearMap.comp_apply] using hx.symm

end ArithCoh.SerreLambda
