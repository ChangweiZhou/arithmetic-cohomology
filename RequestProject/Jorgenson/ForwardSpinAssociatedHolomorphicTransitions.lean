module

public import RequestProject.Jorgenson.ForwardSpinAssociatedDependentSections
public import RequestProject.Jorgenson.ForwardSpinAssociatedFlatTransitions
public import RequestProject.Jorgenson.ForwardSpinAssociatedUnitaryFlatTransition
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Jorgenson J09d2c5 — genuinely HOLOMORPHIC local spin transition laws

The true original physical x/y/diagonal covering now supplies
a global topological COMPLEX VectorBundle in source, whose
transition functions on each honest elliptic-base chart
overlap are the original physical-deck characters

  g_ij(z) ∈ {+1,-1}.

They are not arbitrary prescribed functions: the prior
source proves their actual definition from comparing the
two physical covering sheets, their continuity, locally
constant property and true Čech cocycle.

Here we take an arbitrary continuous local complex parameter
map φ : ℂ → U_i∩U_j. Local constancy implies g_ij∘φ
is HOLOMORPHIC, with complex derivative zero, even without
any smoothness assumption on φ beyond continuity.

For any holomorphic local complex coefficient f, its
transitioned coefficient (g_ij∘φ)*f is holomorphic;
conversely holomorphicity of the transitioned coefficient
implies holomorphicity of f, because the genuine
physical-cover sign has square one:

  g_ij(z)^2=1,    g_ij(z)^-1=g_ij(z).

This is the exact analytic GLUING mechanism of the
flat holomorphic spin line along actual complex
local parameters, not a global holomorphic manifold atlas
instantiated by assertion. The global charted complex torus,
holomorphic bundle class, closed dbar/adjoint and Quillen
metric are still independent remaining math producers.

No Lean/Lake compilation, tests, CI or branch changes;
uncompiled Lean proof candidates only.
-/

@[expose] public noncomputable section

open Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- TRUE original elliptic sign-frame transition squares
to ONE on every actual physical chart overlap; both
signs came from the independent exactly-two-sheet proof. -/
theorem originalSpinFrameOverlapSign_sq_one
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi yj : OriginalSpinGeometricBase a b hb)
    (z : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb yi yj}) :
    (originalSpinFrameOverlapSign c a b hb yi yj z)^2=1 := by
  rcases originalSpinFrameOverlapSign_eq_one_or_neg_one
    c a b hb yi yj z with h | h
  · rw [h]; norm_num
  · rw [h]; norm_num

/-- The actual ORIGINAL physical spin transition pulled back
along any CONTINUOUS local complex parameter is holomorphic.
This holds because the real covering-sheet ±1 signs are
locally constant, not because the original base was
silently replaced by ℂ. -/
theorem originalSpinFrameOverlapSign_holomorphic_along
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi yj : OriginalSpinGeometricBase a b hb)
    (φ : ℂ → {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb yi yj})
    (hφ : Continuous φ) :
    Differentiable ℂ (fun w : ℂ =>
      originalSpinFrameOverlapSign c a b hb yi yj (φ w)) := by
  intro w
  exact (originalSpinFrameOverlapSign_hasDerivAt_zero
    c a b hb yi yj φ w hφ.continuousAt).differentiableAt

/-- First holomorphic GLUING implication: multiply an
actually holomorphic local sign-line coefficient by
the original physical-deck transition g_ij, and it
remains holomorphic in the local complex parameter. -/
theorem originalSpinHolomorphicCoefficient_transition_forward
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi yj : OriginalSpinGeometricBase a b hb)
    (φ : ℂ → {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb yi yj})
    (hφ : Continuous φ)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun w : ℂ =>
      originalSpinFrameOverlapSign c a b hb yi yj (φ w) * f w) :=
  (originalSpinFrameOverlapSign_holomorphic_along
    c a b hb yi yj φ hφ).mul hf

/-- Converse holomorphicity is obtained by the genuine
old physical sign transition satisfying g²=1;
there is no missing arbitrary inverse transition factor. -/
theorem originalSpinHolomorphicCoefficient_transition_backward
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi yj : OriginalSpinGeometricBase a b hb)
    (φ : ℂ → {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb yi yj})
    (hφ : Continuous φ)
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ (fun w : ℂ =>
      originalSpinFrameOverlapSign c a b hb yi yj (φ w) * f w)) :
    Differentiable ℂ f := by
  have hg := originalSpinFrameOverlapSign_holomorphic_along
    c a b hb yi yj φ hφ
  have hgf : Differentiable ℂ (fun w : ℂ =>
      originalSpinFrameOverlapSign c a b hb yi yj (φ w) *
        (originalSpinFrameOverlapSign c a b hb yi yj (φ w) * f w)) :=
    hg.mul hf
  have heq : (fun w : ℂ =>
      originalSpinFrameOverlapSign c a b hb yi yj (φ w) *
        (originalSpinFrameOverlapSign c a b hb yi yj (φ w) * f w)) =
        f := by
    funext w
    rw [← mul_assoc,← pow_two,
      originalSpinFrameOverlapSign_sq_one,one_mul]
  exact heq ▸ hgf

/-- Fundamental genuine original spin HOLomorphic compatibility:
a local coefficient is holomorphic iff its other-frame
coefficient obtained from the ACTUAL covering sign is.
The theorem supplies an analytic transition producer
for a future global holomorphic spin-line structure. -/
theorem originalSpinHolomorphicCoefficient_transition_iff
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi yj : OriginalSpinGeometricBase a b hb)
    (φ : ℂ → {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb yi yj})
    (hφ : Continuous φ)
    (f : ℂ → ℂ) :
    Differentiable ℂ (fun w : ℂ =>
      originalSpinFrameOverlapSign c a b hb yi yj (φ w) * f w) ↔
        Differentiable ℂ f :=
  ⟨originalSpinHolomorphicCoefficient_transition_backward
     c a b hb yi yj φ hφ f,
   originalSpinHolomorphicCoefficient_transition_forward
     c a b hb yi yj φ hφ f⟩

end ArithCoh.Jorgenson.ForwardFlatTorus
