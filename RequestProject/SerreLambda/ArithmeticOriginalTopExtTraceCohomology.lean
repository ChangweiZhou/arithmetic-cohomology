module

public import RequestProject.SerreLambda.ArithmeticOriginalTopExtGeometricTraceHomotopy

/-!
# Original geometric S6 residue trace is inverse on the actual dual H0/H1

The previous module constructs the original normalized geometric residue
trace and original top-Yoneda-Ext trace inverse on the ACTUAL finite
S4/S6 models. It proves their composition chain-homotopic to the
identity on the original negative dual of the Hodge model.

Here we descend THAT SPECIFIC geometric homotopy to BOTH cohomology
modules, with the full H1 cokernel (including torsion). The two
resulting identities establish the geometric trace is a strict
left inverse of its already constructed inverse on both homology
modules; no independent trace scalar or pairing is introduced.

This is an original chosen-embedding algebraic result. It does not
identify Grothendieck trace across different embeddings, nor the
analytic GAGA/Quillen metric, nor the general Mumford section.
No Lean compilation or axiom audit run: source candidate only.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField

namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
    (C : ArithCoh.RelativeCanonical.LCIProjectiveFlatRelativeCurve K)
    (L : C.X.Modules)
    (hL : ArithCoh.RelativeCanonical.LocallyRankOne L)

/-- At the ACTUAL original dual-Hodge H0 kernel, the normalized
geometric residue trace followed by the new original Ext-based
inverse acts as the identity. The equality follows from the
original finite-model chain homotopy, not a rank argument. -/
theorem arithmeticOriginalTopExtGeometricTrace_H0_leftInverse :
    ((arithmeticOriginalTopExtGeometricModelTrace C L hL).comp
      (arithmeticOriginalTopExtGeometricModelInverse C L hL)).H0map =
    LinearMap.id := by
  obtain ⟨H⟩ :=
    arithmeticOriginalTopExtGeometricTrace_inverse_homotopy C L hL
  have h := H.H0map_eq_of_homotopy
  simpa only [TwoTermHom.H0map_id] using h

/-- Same genuine trace normalization on the FULL original dual-Hodge
H1 cokernel, retaining ALL integral torsion. The original S6
geometric homotopy supplies equality of the actual induced maps. -/
theorem arithmeticOriginalTopExtGeometricTrace_H1_leftInverse :
    ((arithmeticOriginalTopExtGeometricModelTrace C L hL).comp
      (arithmeticOriginalTopExtGeometricModelInverse C L hL)).H1map =
    LinearMap.id := by
  obtain ⟨H⟩ :=
    arithmeticOriginalTopExtGeometricTrace_inverse_homotopy C L hL
  have h := H.H1map_eq_of_homotopy
  simpa only [TwoTermHom.H1map_id] using h

/-- Explicit H0 pointwise identity for the original negative-dual
Hodge model under the SAME trace and Ext inverse maps. -/
theorem arithmeticOriginalTopExtGeometricTrace_H0_section
    (x : TwoTermH0
      (DRR.dualD (originalTopExtTraceSourceModel C L hL).d)) :
    (arithmeticOriginalTopExtGeometricModelTrace C L hL).H0map
      ((arithmeticOriginalTopExtGeometricModelInverse C L hL).H0map x) = x := by
  have h := LinearMap.congr_fun
    (arithmeticOriginalTopExtGeometricTrace_H0_leftInverse C L hL) x
  simpa only [TwoTermHom.H0map_comp, LinearMap.comp_apply, LinearMap.id_apply]
    using h

/-- Full original H1 trace evaluation remains identity on every
class of the native torsion-sensitive cokernel. -/
theorem arithmeticOriginalTopExtGeometricTrace_H1_class
    (x : TwoTermH1
      (DRR.dualD (originalTopExtTraceSourceModel C L hL).d)) :
    (arithmeticOriginalTopExtGeometricModelTrace C L hL).H1map
      ((arithmeticOriginalTopExtGeometricModelInverse C L hL).H1map x) = x := by
  have h := LinearMap.congr_fun
    (arithmeticOriginalTopExtGeometricTrace_H1_leftInverse C L hL) x
  simpa only [TwoTermHom.H1map_comp, LinearMap.comp_apply, LinearMap.id_apply]
    using h

end ArithCoh.SerreLambda
