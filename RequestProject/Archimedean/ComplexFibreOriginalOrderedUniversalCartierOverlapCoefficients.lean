import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalCommonCartierAtlas
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleCartierTransitions
import RequestProject.Vasiu.IdealSheafModuleFrames

/-!
# TRUE ORIGINAL Cartier overlap coefficients on DIFFERENT affine charts

The previous result constructs one common atlas of the
ACTUAL original universal ordered double divisor, with
both tautological ideals and their genuine product
framed on the SAME affine opens.

A same-open transition formula is insufficient for
global sheaf gluing. Here we work with ANY TWO DIFFERENT
chart indices p and q of this actual atlas, and ANY
original affine refinement W contained in BOTH opens.

The original structure-sheaf restriction maps transport
the four genuine equations t1_p, t2_p, t1_q, t2_q
into O_T(W). By the ACTUAL IdealSheafData.map_ideal
law, both first-point equations generate the SAME
first ideal I1(W), and both second-point equations
generate the SAME second ideal I2(W).

Regularity is preserved by the original FLAT affine
restriction maps, so the genuine Cartier transition
uniqueness theorem supplies a unique unit u1 and u2.
We derive directly on W:

  res_q(t1_q) = u1 * res_p(t1_p),
  res_q(t2_q) = u2 * res_p(t2_p),
  res_q(t1_q*t2_q) =
       (u1*u2) * res_p(t1_p*t2_p).

The third identity is for the ACTUAL double IDEAL
on the original nonreduced diagonal, not a chosen
symmetric-square scalar.

This is the precise algebraic overlap producer
needed to prove the equality of the genuine
lineFrameCocycle transitions for the product ideal
versus the tensor of the two individual ideals.

Still needed: translate these original affine-frame
equations through the categorical
lineCoordinatesOfRestrictionIso maps, and use the sheaf
separatedness criterion to verify the transition
identity over nonaffine overlaps.

Source only. No Lean/Lake/CI, no new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open nonZeroDivisors

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual original section ideal equation,
transported by the genuine sheaf restriction map from
a common Cartier chart p to an arbitrary smaller
original affine open W. -/
theorem originalUniversalFirstEquation_restrict
    (p : OriginalUniversalCartierPairChart C σ)
    (W : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
    (h : W ≤ p.U)
    :
    complexFibreOriginalOrderedAffineFirstIdeal C σ W =
      Ideal.span {((complexFibreOriginalOrderedDoubleTotal C σ).presheaf.map
        (homOfLE h).op).hom p.t1} := by
  rw [← (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.map_ideal h,
    p.firstEq, Ideal.map_span, Set.image_singleton]
  rfl

/-- Genuine second original section equation under ANY
affine restriction, without assuming a frame ratio. -/
theorem originalUniversalSecondEquation_restrict
    (p : OriginalUniversalCartierPairChart C σ)
    (W : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
    (h : W ≤ p.U) :
    complexFibreOriginalOrderedAffineSecondIdeal C σ W =
      Ideal.span {((complexFibreOriginalOrderedDoubleTotal C σ).presheaf.map
        (homOfLE h).op).hom p.t2} := by
  rw [← (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.map_ideal h,
    p.secondEq, Ideal.map_span, Set.image_singleton]
  rfl

/-- The ACTUAL product Cartier equation likewise
restricts to the product of restricted section
equations, exactly as a genuine ideal sheaf must. -/
theorem originalUniversalDoubleEquation_restrict
    (p : OriginalUniversalCartierPairChart C σ)
    (W : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
    (h : W ≤ p.U) :
    complexFibreOriginalOrderedAffineDoubleIdeal C σ W =
      Ideal.span {((complexFibreOriginalOrderedDoubleTotal C σ).presheaf.map
        (homOfLE h).op).hom (p.t1 * p.t2)} := by
  rw [← (complexFibreOriginalOrderedDoubleIdeal C σ).map_ideal h,
    OriginalUniversalCartierPairChart.doubleEq C σ p, Ideal.map_span, Set.image_singleton]
  rfl

/-- On every genuine original affine overlap refinement
of two arbitrary COMMON Cartier charts, the double-ideal
transition unit is the PRODUCT of the separately produced
first- and second-ideal transition units. In particular
this does not require a new smooth parameter on the diagonal. -/
theorem originalUniversalCartierOverlap_productTransition
    (p q : OriginalUniversalCartierPairChart C σ)
    (W : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
    (hp : W ≤ p.U) (hq : W ≤ q.U) :
    let X := complexFibreOriginalOrderedDoubleTotal C σ
    let ρp := (X.presheaf.map (homOfLE hp).op).hom
    let ρq := (X.presheaf.map (homOfLE hq).op).hom
    ∃ (u1 u2 : Γ(X,W)ˣ),
      ρq q.t1 = (u1 : Γ(X,W)) * ρp p.t1 ∧
      ρq q.t2 = (u2 : Γ(X,W)) * ρp p.t2 ∧
      ρq (q.t1*q.t2) =
        ((u1*u2 : Γ(X,W)ˣ) : Γ(X,W)) * ρp (p.t1*p.t2) ∧
      complexFibreOriginalOrderedAffineDoubleIdeal C σ W =
        Ideal.span {ρp (p.t1*p.t2)} ∧
      complexFibreOriginalOrderedAffineDoubleIdeal C σ W =
        Ideal.span {ρq (q.t1*q.t2)} := by
  dsimp only
  let X := complexFibreOriginalOrderedDoubleTotal C σ
  let ρp := (X.presheaf.map (homOfLE hp).op).hom
  let ρq := (X.presheaf.map (homOfLE hq).op).hom
  have ht1 : ρp p.t1 ∈ nonZeroDivisors Γ(X,W) :=
    VasiuICM.affineRestriction_mem_nonZeroDivisors p.U W hp p.regular1
  have ht2 : ρp p.t2 ∈ nonZeroDivisors Γ(X,W) :=
    VasiuICM.affineRestriction_mem_nonZeroDivisors p.U W hp p.regular2
  have h1p := originalUniversalFirstEquation_restrict C σ p W hp
  have h2p := originalUniversalSecondEquation_restrict C σ p W hp
  have h1q := originalUniversalFirstEquation_restrict C σ q W hq
  have h2q := originalUniversalSecondEquation_restrict C σ q W hq
  obtain ⟨u1,u2,h1,h2,hD,hDp,hDq⟩ :=
    complexFibreOriginalOrderedDoubleCartierFrameChange C σ W
      (ρp p.t1) (ρp p.t2) (ρq q.t1) (ρq q.t2)
      ht1 ht2 h1p h2p h1q h2q
  refine ⟨u1,u2,h1,h2,?_,?_,?_⟩
  · calc
      ρq (q.t1*q.t2) = (ρq q.t1)*(ρq q.t2) := map_mul _ _ _
      _ = ((u1*u2 : Γ(X,W)ˣ) : Γ(X,W)) *
            ((ρp p.t1)*(ρp p.t2)) := hD
      _ = ((u1*u2 : Γ(X,W)ˣ) : Γ(X,W)) *
            ρp (p.t1*p.t2) := by rw [map_mul]
  · simpa only [map_mul] using hDp
  · simpa only [map_mul] using hDq

end ArithCoh.Archimedean
