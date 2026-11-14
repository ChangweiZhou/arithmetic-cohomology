module

public import RequestProject.Jorgenson.ForwardSpinAssociatedFlatCocycle
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Clopen
public import Mathlib.Tactic.FunProp

/-!
# The ORIGINAL flat spin sign transition has zero local derivative and preserves norm

Iteration-7 geometric source constructs CONTINUOUS actual
x/y/diagonal sign-associated complex line local frames on the
original elliptic base, derives ±1 transitions from the
literal physical covering deck, and proves their honest
triple-overlap Čech cocycle.

This source obtains the analytic properties required for the
true geometric holomorphic/Dolbeault gluing:

  * every sign transition preserves the original Hermitian
    complex norm EXACTLY (unitary structure group {±1});
  * transitions are LOCALLY CONSTANT, not merely continuous;
  * along ANY continuous map from a complex-coordinate
    neighborhood into the overlap, their complex derivative is
    literally ZERO.

The zero-derivative statement is derived from the explicit
clopen partition comparing ACTUAL physical covering sheets,
rather than postulating dbar(connection transition)=0.

For the original first-order dbar this guarantees the usual
compatibility of local formulae when a genuine smooth-line atlas
and its C¹ section spaces are attached:

    dbar( g_ij * s_j ) = g_ij * dbar(s_j),

as g_ij is locally constant. We do NOT claim here to have built
the closed global dbar operator, its adjoint, or Quillen metric;
those are distinct remaining geometric producers.

No Lean/Lake/CI; source-level candidate only.
-/

@[expose] public noncomputable section

open Set Topology Filter

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Every geometric original transition value is a complex
unit because it is ACTUALLY +1 or -1, independently of any
chosen metric convention. -/
theorem originalSpinFrameOverlapSign_norm_one
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb)
    (z : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb y y'}) :
    ‖originalSpinFrameOverlapSign c a b hb y y' z‖ = 1 := by
  rcases originalSpinFrameOverlapSign_eq_one_or_neg_one
    c a b hb y y' z with h | h
  · simp [h]
  · simp [h]

theorem originalSpinFrameOverlapSign_ne_zero
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb)
    (z : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb y y'}) :
    originalSpinFrameOverlapSign c a b hb y y' z ≠ 0 := by
  intro hz
  have hn := originalSpinFrameOverlapSign_norm_one c a b hb y y' z
  rw [hz,norm_zero] at hn
  norm_num at hn

/-- On every overlap the independently descended sign-line
Hermitian metric is EXACTLY preserved by the genuine ORIGINAL
physical sheet transition. No eta or Quillen constant is used. -/
theorem originalSpinFrameOverlapSign_norm_mul
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb)
    (z : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb y y'})
    (v : ℂ) :
    ‖originalSpinFrameOverlapSign c a b hb y y' z*v‖ = ‖v‖ := by
  rw [norm_mul,originalSpinFrameOverlapSign_norm_one,one_mul]

/-- The canonical original sign-associated Hermitian fibre norm
in each ACTUAL continuous local frame is literally |v|. -/
theorem originalSpinAssociatedLocalFrame_norm
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (z : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinCoverFrameBase c a b hb y})
    (v : ℂ) :
    originalSpinAssociatedFibreNorm c a b hb
      (originalSpinAssociatedLocalFrame c a b hb y (z,v)) = ‖v‖ :=
  originalSpinAssociatedFibreNorm_class c a b hb
    (originalSpinPhysicalLocalSheet c a b hb y false z) v

/-- The ACTUAL original geometric sign transition is locally
constant at every overlap point. This is stronger than
continuity and is proved using the original closed-and-open
same-sheet versus deck-sheet partition, NOT a holomorphic
bundle axiom. -/
theorem originalSpinFrameOverlapSign_locallyConstant
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb)
    (z : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb y y'}) :
    ∃ U : Set {z : OriginalSpinGeometricBase a b hb //
        z ∈ originalSpinFrameOverlap c a b hb y y'},
      IsOpen U ∧ z ∈ U ∧
      (∀ w ∈ U,
        originalSpinFrameOverlapSign c a b hb y y' w =
          originalSpinFrameOverlapSign c a b hb y y' z) := by
  classical
  let A := originalSpinFrameOverlapSameSet c a b hb y y'
  have hcl : IsClopen A :=
    originalSpinFrameOverlapSameSet_clopen c a b hb y y'
  by_cases hz : z ∈ A
  · refine ⟨A,hcl.2,hz,?_⟩
    intro w hw
    simp [originalSpinFrameOverlapSign,A,hw,hz]
  · refine ⟨Aᶜ,hcl.1.isOpen_compl,hz,?_⟩
    intro w hw
    have hn : w ∉ A := hw
    simp [originalSpinFrameOverlapSign,A,hn,hz]

/-- An original flat sign transition has ZERO COMPLEX DERIVATIVE
along ANY continuous complex-coordinate parametrization of a
chart overlap. The proof is genuine local constancy plus the
definition of HasDerivAt; no differentiability of the
parametrization is required for a locally constant composition. -/
theorem originalSpinFrameOverlapSign_hasDerivAt_zero
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb)
    (φ : ℂ →
      {z : OriginalSpinGeometricBase a b hb //
        z ∈ originalSpinFrameOverlap c a b hb y y'})
    (t : ℂ) (hφ : ContinuousAt φ t) :
    HasDerivAt
      (fun w : ℂ =>
        originalSpinFrameOverlapSign c a b hb y y' (φ w)) 0 t := by
  obtain ⟨U,hU,ht,hconst⟩ :=
    originalSpinFrameOverlapSign_locallyConstant
      c a b hb y y' (φ t)
  have hmem : (fun w : ℂ => φ w) ⁻¹' U ∈ 𝓝 t :=
    hφ.preimage_mem_nhds (hU.mem_nhds ht)
  have hevent :
      (fun w : ℂ =>
        originalSpinFrameOverlapSign c a b hb y y' (φ w)) =ᶠ[𝓝 t]
      (fun _ : ℂ =>
        originalSpinFrameOverlapSign c a b hb y y' (φ t)) :=
    by
      filter_upwards [hmem] with w hw
      exact hconst (φ w) hw
  exact (hasDerivAt_const t
    (originalSpinFrameOverlapSign c a b hb y y' (φ t))).congr_of_eventuallyEq hevent

end ArithCoh.Jorgenson.ForwardFlatTorus
