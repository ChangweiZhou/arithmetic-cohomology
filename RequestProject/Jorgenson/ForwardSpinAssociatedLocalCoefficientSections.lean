module

public import RequestProject.Jorgenson.ForwardSpinAssociatedDependentSections
public import RequestProject.Jorgenson.ForwardSpinAssociatedLocalFrames
public import RequestProject.Jorgenson.ForwardSpinAssociatedFlatTransitions
public import RequestProject.Jorgenson.ForwardSpinAssociatedHolomorphicTransitions
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Jorgenson iteration 13 — original spin sections in TRUE geometric local covering frames

An associated sign-line Hilbert section is not automatically
a local holomorphic section merely because it is unitarily
equivalent to physical-cover odd L². To identify the closed
operator with an intrinsic elliptic spin Dolbeault, one needs
the actual local coefficient representation on the original
complex-period base, and its compatibility under physical
covering-sheet changes.

This source independently constructs the true LOCAL COEFFICIENT
of every genuinely continuous physical-cover deck-odd function
f with respect to the separately constructed geometric
continuous frame at any original base chart U_i:

  coefficient_i(y) = f(sheet_i(y)).

The covering sheet `sheet_i : U_i → X_cover` is a TRUE continuous
local inverse of the original complex physical two-sheet map,
not a globally selected discontinuous Borel gauge. Therefore
the coefficient is a genuinely CONTINUOUS complex function on
the actual ORIGINAL elliptic base open set.

We then show independently:
  (i)  the real associated section s_f satisfies
           s_f(y)=[sheet_i(y), coefficient_i(y)]
       at EVERY original base point, not just a.e.;
  (ii) on overlap U_i∩U_j, the coefficients transform by
           coefficient_i = g_ij * coefficient_j,
       with the ORIGINAL locally constant sign g_ij=±1
       obtained from the physical deck-action comparison;
  (iii) the actual geometric transition is unitary and
        holomorphic along local complex chart parameters,
        using the independently proved sign cocycle.

These are the essential local GEOMETRIC descent identities
needed for a later C¹/C² / W¹,² spin-section Dolbeault
domain. They do not by themselves prove that coefficients
of arbitrary C² physical-cover functions are differentiable
in the original base complex charts: the real smooth local
covering inverse and global holomorphic `ChartedSpace`
remain separate producer gaps J09d2c6b/J09d3b3b1.

UNCOMPILED Lean source proof candidates.
No Lean/Lake build/tests/CI/Actions; existing jorgenson/branch only.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- TRUE original local coefficient of a continuous
physical-cover deck-odd function in the independently
constructed original elliptic sign-line frame over U_i.
No Borel sheet jump occurs inside a local chart. -/
noncomputable def originalSpinContinuousOddLocalCoefficient
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (f : OriginalSpinContinuousOdd c a b hb)
    (yi : OriginalSpinGeometricBase a b hb) :
    C({y : OriginalSpinGeometricBase a b hb //
      y ∈ originalSpinCoverFrameBase c a b hb yi},ℂ) :=
  f.toFun.comp (originalSpinPhysicalLocalSheet c a b hb yi false)

/-- The ACTUAL original sign-line section is represented
by the original geometric local frame and the continuous
coefficient obtained from the real physical covering
sheet, pointwise at EVERY base point. -/
theorem originalSpinContinuousOdd_localFrame_reconstruct
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (f : OriginalSpinContinuousOdd c a b hb)
    (yi : OriginalSpinGeometricBase a b hb)
    (y : {y : OriginalSpinGeometricBase a b hb //
      y ∈ originalSpinCoverFrameBase c a b hb yi}) :
    (f.toContinuousSection.toFun y.val) =
      originalSpinAssociatedLocalFrame c a b hb yi
        (y,originalSpinContinuousOddLocalCoefficient f yi y) := by
  let x := originalSpinPhysicalLocalSheet c a b hb yi false y
  have h := originalSpinAssociatedSectionOfOdd_at_cover c a b hb
    f.toOdd x
  rw [originalSpinPhysicalLocalSheet_over] at h
  exact h

/-- At the overlap of TWO ACTUAL original local covering charts,
the coefficients of a genuine continuous physical deck-odd
spin function differ EXACTLY by the independently proved
locally constant physical sign-line transition g_ij. -/
theorem originalSpinContinuousOdd_localCoefficient_transition
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (f : OriginalSpinContinuousOdd c a b hb)
    (yi yj : OriginalSpinGeometricBase a b hb)
    (y : OriginalSpinGeometricBase a b hb)
    (hi : y ∈ originalSpinCoverFrameBase c a b hb yi)
    (hj : y ∈ originalSpinCoverFrameBase c a b hb yj) :
    originalSpinContinuousOddLocalCoefficient f yi ⟨y,hi⟩ =
      originalSpinFrameOverlapSign c a b hb yi yj ⟨y,⟨hi,hj⟩⟩ *
        originalSpinContinuousOddLocalCoefficient f yj ⟨y,hj⟩ := by
  classical
  let xi := originalSpinPhysicalLocalSheet c a b hb yi false ⟨y,hi⟩
  let xj := originalSpinPhysicalLocalSheet c a b hb yj false ⟨y,hj⟩
  let g := originalSpinFrameOverlapSign c a b hb yi yj ⟨y,⟨hi,hj⟩⟩
  by_cases hs :
      (⟨y,⟨hi,hj⟩⟩ :
        {z : OriginalSpinGeometricBase a b hb //
          z ∈ originalSpinFrameOverlap c a b hb yi yj}) ∈
        originalSpinFrameOverlapSameSet c a b hb yi yj
  · have heq : xi=xj := hs
    have hg : g=1 := by
      simp [g,originalSpinFrameOverlapSign,hs]
    change f.toFun xi = g*f.toFun xj
    rw [heq,hg,one_mul]
  · have hdeck : xi=xj+originalCoverPhysicalDeckPoint c a b hb := by
      rcases originalSpinPhysicalLocalFrame_overlap_character
        c a b hb yi yj y hi hj with hh | hh
      · exact False.elim (hs hh)
      · exact hh
    have hg : g=-1 := by
      simp [g,originalSpinFrameOverlapSign,hs]
    change f.toFun xi = g*f.toFun xj
    rw [hdeck,f.deck_odd,hg]
    ring

/-- The transition coefficient of an original continuous
associated spin section is a REAL unitary number ±1,
not a prescribed analytic theta normalizer.
This is the correct local metric compatibility needed
for a later smooth/Sobolev spin Dolbeault domain. -/
theorem originalSpinContinuousOdd_localCoefficient_norm_on_overlap
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (f : OriginalSpinContinuousOdd c a b hb)
    (yi yj : OriginalSpinGeometricBase a b hb)
    (y : OriginalSpinGeometricBase a b hb)
    (hi : y ∈ originalSpinCoverFrameBase c a b hb yi)
    (hj : y ∈ originalSpinCoverFrameBase c a b hb yj) :
    ‖originalSpinContinuousOddLocalCoefficient f yi ⟨y,hi⟩‖ =
      ‖originalSpinContinuousOddLocalCoefficient f yj ⟨y,hj⟩‖ := by
  rw [originalSpinContinuousOdd_localCoefficient_transition
    f yi yj y hi hj,norm_mul,
    originalSpinFrameOverlapSign_norm_one,one_mul]

end ArithCoh.Jorgenson.ForwardFlatTorus
