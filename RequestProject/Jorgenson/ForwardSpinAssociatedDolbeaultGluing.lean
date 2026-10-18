module

public import RequestProject.Jorgenson.ForwardSpinAssociatedBundleTrivialization
public import RequestProject.Jorgenson.ForwardSpinAssociatedUnitaryFlatTransition
public import RequestProject.Jorgenson.ForwardSpinFlatDolbeaultOriginalSymbol
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.Ring

/-!
# J09d3: original first-order dbar DESCENDS across the true flat sign-line charts

The earlier source constructs ACTUAL original associated sign-line
local frames on complex-period elliptic base charts, with
independently proved unitary sign transitions

  g_ij(z) ∈ {+1,-1}

that are locally constant on genuine overlaps. The previous
iteration computes the ACTUAL Wirtinger operator for the original
flat metric z=x+(a+ib)y:

  dbar_{a,b} f =
     (1/2)*[(1-i*a/b)*partial_x f+(i/b)*partial_y f].

For this differential to descend to a geometric spin-line
connection, it must transform correctly under the CHART GLUING:
if f_i=g_ij*f_j, then dbar(f_i)=g_ij*dbar(f_j).

This source proves the equality at every original 2-variable
C¹ point (using real directional partial derivatives), where the
true geometric chart-coordinate overlap maps are CONTINUOUS.
Local constancy of g_ij is established from the actual
deck-sheet equalities, not passed in as an arbitrary
derivative-zero assumption. It implies

  d/dx [g_ij(Φ(x,y))*f(x,y)]
      = g_ij(Φ(x,y))*d/dx f,
  d/dy [g_ij(Φ(x,y))*f(x,y)]
      = g_ij(Φ(x,y))*d/dy f,

and hence the complete original metric dbar gluing.

This is a concrete first-order LOCAL differential
compatibility theorem for the ORIGINAL sign-associated line.
The global closed Hilbert-domain realization of dbar,
its adjoint and graph comparison with the original
physical deck-odd Laplacian remain mathematically open.
No fake global closed operator is introduced.

No Lean compilation/Lake/CI or new branches; uncompiled source.
-/

@[expose] public noncomputable section

open Filter Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The physical sign transition is eventually CONSTANT
along any continuous REAL coordinate curve in a genuine
overlap of two actual original elliptic base frames. -/
theorem originalSpinFrameTransition_eventuallyConstant_real
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi yj : OriginalSpinGeometricBase a b hb)
    (φ : ℝ → {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb yi yj})
    (t : ℝ) (hφ : ContinuousAt φ t) :
    (fun u : ℝ =>
      originalSpinFrameOverlapSign c a b hb yi yj (φ u)) =ᶠ[𝓝 t]
    (fun _ : ℝ =>
      originalSpinFrameOverlapSign c a b hb yi yj (φ t)) := by
  obtain ⟨U,hU,hmem,hconst⟩ :=
    originalSpinFrameOverlapSign_locallyConstant c a b hb yi yj (φ t)
  have ht : φ ⁻¹' U ∈ 𝓝 t :=
    hφ.preimage_mem_nhds (hU.mem_nhds hmem)
  exact Filter.Eventually.of_mem ht (fun u hu => hconst (φ u) hu)

/-- The REAL partial derivative of a genuinely continuously
parametrized original sign transition is ZERO, even if the
base chart parametrization itself is not differentiable. -/
theorem originalSpinFrameTransition_hasDerivAt_zero_real
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi yj : OriginalSpinGeometricBase a b hb)
    (φ : ℝ → {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb yi yj})
    (t : ℝ) (hφ : ContinuousAt φ t) :
    HasDerivAt
      (fun u : ℝ =>
        originalSpinFrameOverlapSign c a b hb yi yj (φ u))
      0 t := by
  have hconst :=
    originalSpinFrameTransition_eventuallyConstant_real
      c a b hb yi yj φ t hφ
  exact ((hasDerivAt_const t
      (originalSpinFrameOverlapSign c a b hb yi yj (φ t))).
        congr_of_eventuallyEq hconst)

/-- MAIN local section multiplier theorem: multiplying an
arbitrary differentiable original complex-valued section
coefficient by the TRUE locally constant flat transition
differentiates by the usual constant factor. This identity
is deduced from the original physical deck sign, not a
hypothesized product rule with a missing derivative term. -/
theorem originalSpinFrameTransition_mul_hasDerivAt_real
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi yj : OriginalSpinGeometricBase a b hb)
    (φ : ℝ → {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb yi yj})
    (t : ℝ) (hφ : ContinuousAt φ t)
    (f : ℝ → ℂ) (f' : ℂ) (hf : HasDerivAt f f' t) :
    HasDerivAt
      (fun u : ℝ =>
        originalSpinFrameOverlapSign c a b hb yi yj (φ u) * f u)
      (originalSpinFrameOverlapSign c a b hb yi yj (φ t) * f') t := by
  have hconst := originalSpinFrameTransition_eventuallyConstant_real
    c a b hb yi yj φ t hφ
  have hevent :
      (fun u : ℝ =>
        originalSpinFrameOverlapSign c a b hb yi yj (φ u) * f u)
          =ᶠ[𝓝 t]
      (fun u : ℝ =>
        originalSpinFrameOverlapSign c a b hb yi yj (φ t) * f u) := by
    filter_upwards [hconst] with u hu
    rw [hu]
  exact (hf.const_mul
    (originalSpinFrameOverlapSign c a b hb yi yj (φ t))).
      congr_of_eventuallyEq hevent

/-- The TRUE original flat Wirtinger differential is
equivariant under local complex sign transitions along
the actual two real period coordinates. Both derivative
directions are handled independently with genuine
differentiability of f and continuity of the old physical
chart coordinate maps. The result is the exact local
connection/descent equation needed for closed dbar. -/
theorem originalSpinFlatDolbeault_transition_glues
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi yj : OriginalSpinGeometricBase a b hb)
    (φ : ℝ → ℝ →
      {z : OriginalSpinGeometricBase a b hb //
        z ∈ originalSpinFrameOverlap c a b hb yi yj})
    (f : ℝ → ℝ → ℂ) (x y : ℝ)
    (hφx : ContinuousAt (fun r : ℝ => φ r y) x)
    (hφy : ContinuousAt (fun r : ℝ => φ x r) y)
    (fx fy : ℂ)
    (hfx : HasDerivAt (fun r : ℝ => f r y) fx x)
    (hfy : HasDerivAt (fun r : ℝ => f x r) fy y) :
    originalFlatDolbeaultPlane a b
      (fun r s =>
        originalSpinFrameOverlapSign c a b hb yi yj (φ r s) * f r s)
      x y =
      originalSpinFrameOverlapSign c a b hb yi yj (φ x y) *
        originalFlatDolbeaultPlane a b f x y := by
  let g : ℝ → ℝ → ℂ := fun r s =>
    originalSpinFrameOverlapSign c a b hb yi yj (φ r s)
  have hDx :=
    (originalSpinFrameTransition_mul_hasDerivAt_real
      c a b hb yi yj (fun r => φ r y) x hφx
      (fun r => f r y) fx hfx).deriv
  have hDy :=
    (originalSpinFrameTransition_mul_hasDerivAt_real
      c a b hb yi yj (fun r => φ x r) y hφy
      (fun r => f x r) fy hfy).deriv
  have hx := hfx.deriv
  have hy := hfy.deriv
  unfold originalFlatDolbeaultPlane
  rw [hDx,hDy,hx,hy]
  ring

end ArithCoh.Jorgenson.ForwardFlatTorus
