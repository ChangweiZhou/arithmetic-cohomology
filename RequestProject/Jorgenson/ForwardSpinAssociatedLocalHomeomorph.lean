module

public import RequestProject.Jorgenson.ForwardSpinAssociatedFirstSheetOpen
public import RequestProject.Jorgenson.ForwardSpinAssociatedUnitaryFlatTransition
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Tactic.FunProp

/-!
# J09d2c4 CLOSED: ACTUAL LOCAL HOMEOMORPHISM of the original sign line

The original physical elliptic double cover P_c : X_c -> B and
the associated deck-sign quotient E_c = (X_c×ℂ)/(x,v)~(x+d,-v)
are concrete geometric constructions from original periods.

Previous steps prove independently:
  (1) the two physical covering local sheets are actual continuous
      sections, with the first sheet a HOMEOMORPHISM onto an OPEN
      subset S_y of the original physical covering quotient;
  (2) the geometric sign-associated class map X_c×ℂ -> E_c
      is an OPEN QUOTIENT map by exact two-orbit saturation;
  (3) F_y : U_y×ℂ -> E_c defined by
          F_y(z,v) = [sheet_false(z),v]
      is continuous and OPEN;
  (4) for each z∈U_y and each original associated fibre element
      t above z there is a UNIQUE v∈ℂ with F_y(z,v)=t.

This source combines those precise original-object inputs to
construct an ACTUAL HOMEOMORPHISM

  U_y × ℂ  ≃ₜ  { t : E_c // projection(t) ∈ U_y }.

The proof does not postulate continuity of the inverse: it follows
from OPENNESS of the true local frame and bijectivity, in the
canonical associated quotient topology. The inverse explicitly
takes a fibre element to its genuine base coordinate and its
unique complex coordinate in the original physical first sheet.

These homeomorphisms cover the original base, their transition
functions have already been independently shown to be locally
constant unitary ±1 and to satisfy an actual Cech cocycle.
Thus the mathematical J09d2c4 local inverse-continuity obstruction
has an unconditional SOURCE-LEVEL producer. Packaging Mathlib's
specific FiberBundle/VectorBundle class and analytic/holomorphic
sections remains separate; no such conclusion is smuggled in here.

NO Lean/Lake compilation, tests, CI, or new branch.
All declarations are uncompiled Lean proof candidates.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Actual original sign-line total elements whose original
geometric base projection lies in the OPEN Bool-covering chart. -/
def OriginalSpinAssociatedLocalTotal
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :=
  {t : OriginalSpinAssociatedTotal c a b hb //
    originalSpinAssociatedProjection c a b hb t ∈
      originalSpinCoverFrameBase c a b hb y}

instance originalSpinAssociatedLocalTotalTopology
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    TopologicalSpace (OriginalSpinAssociatedLocalTotal c a b hb y) :=
  inferInstanceAs (TopologicalSpace {t : OriginalSpinAssociatedTotal c a b hb //
    originalSpinAssociatedProjection c a b hb t ∈
      originalSpinCoverFrameBase c a b hb y})

/-- The source-local geometric sign frame has target in the
actual associated total space over its original base open set. -/
def originalSpinAssociatedLocalFrameInto
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    ({z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinCoverFrameBase c a b hb y} × ℂ) →
      OriginalSpinAssociatedLocalTotal c a b hb y :=
  fun p =>
    ⟨originalSpinAssociatedLocalFrame c a b hb y p, by
      rw [originalSpinAssociatedLocalFrame_over]
      exact p.1.property⟩

/-- The local sign-line coordinate map is CONTINUOUS on the
canonical quotient topology, because its underlying original
physical-cover frame was previously constructed as a
continuous complex-fibre class map. -/
theorem originalSpinAssociatedLocalFrameInto_continuous
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    Continuous (originalSpinAssociatedLocalFrameInto c a b hb y) :=
  Continuous.subtype_mk
    (originalSpinAssociatedLocalFrame c a b hb y).continuous _

/-- INVERSE CONTINUITY will follow from the fact that the
frame's images of ALL open sets are open in the ORIGINAL
associated line, proved from the real Bool first-sheet OPEN
embedding and the genuine deck-sign OPEN quotient. -/
theorem originalSpinAssociatedLocalFrameInto_isOpenMap
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    IsOpenMap (originalSpinAssociatedLocalFrameInto c a b hb y) :=
  (originalSpinAssociatedLocalFrame_isOpenMap c a b hb y).subtype_mk (by
      intro p
      exact (originalSpinAssociatedLocalFrame_over c a b hb y
        p.1 p.2) ▸ p.1.property)

/-- The source local frame is INJECTIVE over the entire open
chart U_y×ℂ. Equality of associated classes forces equality
of their ACTUAL base points, then equality of complex
coordinates at the same ORIGINAL first physical covering sheet. -/
theorem originalSpinAssociatedLocalFrameInto_injective
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    Function.Injective (originalSpinAssociatedLocalFrameInto
      c a b hb y) := by
  intro p q heq
  rcases p with ⟨z,v⟩
  rcases q with ⟨w,u⟩
  have hproj := congrArg
    (fun t : OriginalSpinAssociatedLocalTotal c a b hb y =>
      originalSpinAssociatedProjection c a b hb t.val) heq
  have hzw : z = w := by
    apply Subtype.ext
    simpa only [originalSpinAssociatedLocalFrameInto,
      originalSpinAssociatedLocalFrame_over] using hproj
  subst w
  have hclass := congrArg Subtype.val heq
  have hv : v = u :=
    originalSpinAssociatedClass_injective_at c a b hb
      (originalSpinPhysicalLocalSheet c a b hb y false z)
      (by
        simpa only [originalSpinAssociatedLocalFrameInto,
          originalSpinAssociatedLocalFrame] using hclass)
  exact Prod.ext rfl hv

/-- SURJECTIVITY comes from the earlier independently
constructed UNIQUE original sign-associated fibre coordinate
at the chosen physical first sheet. No abstract vector bundle
triviality is assumed. -/
theorem originalSpinAssociatedLocalFrameInto_surjective
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    Function.Surjective (originalSpinAssociatedLocalFrameInto
      c a b hb y) := by
  intro t
  let z : {z : OriginalSpinGeometricBase a b hb //
    z ∈ originalSpinCoverFrameBase c a b hb y} :=
      ⟨originalSpinAssociatedProjection c a b hb t.val,t.property⟩
  obtain ⟨v,hv,_⟩ :=
    originalSpinAssociatedLocalFrame_fibre_unique c a b hb
      y z t.val rfl
  refine ⟨(z,v),?_⟩
  apply Subtype.ext
  exact hv

/-- MAIN J09d2c4 RESULT: the actual local original sign-associated
complex line, restricted to each real OPEN original-base chart,
IS HOMEOMORPHIC to the product of that chart with ℂ.
The inverse is continuous because the genuine frame is a
bijective OPEN map, not because it was assigned a desired
topological vector bundle structure by fiat. -/
noncomputable def originalSpinAssociatedLocalFrameHomeomorph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    ({z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinCoverFrameBase c a b hb y} × ℂ) ≃ₜ
      OriginalSpinAssociatedLocalTotal c a b hb y :=
  (Equiv.ofBijective
    (originalSpinAssociatedLocalFrameInto c a b hb y)
    ⟨originalSpinAssociatedLocalFrameInto_injective c a b hb y,
      originalSpinAssociatedLocalFrameInto_surjective c a b hb y⟩).toHomeomorphOfContinuousOpen
      (originalSpinAssociatedLocalFrameInto_continuous c a b hb y)
      (originalSpinAssociatedLocalFrameInto_isOpenMap c a b hb y)

/-- The original geometric base of the sign-line homeomorphism
is the actual original elliptic torus point: it never changes
under local trivialization or inverse. -/
theorem originalSpinAssociatedLocalFrameHomeomorph_over
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (p : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinCoverFrameBase c a b hb y} × ℂ) :
    originalSpinAssociatedProjection c a b hb
      ((originalSpinAssociatedLocalFrameHomeomorph c a b hb y p).val) =
        p.1.val := by
  change originalSpinAssociatedProjection c a b hb
    (originalSpinAssociatedLocalFrame c a b hb y p) = p.1.val
  exact originalSpinAssociatedLocalFrame_over c a b hb y p.1 p.2

/-- The actual Hermitian metric on the ORIGINAL associated
geometric sign-line is standard Euclidean absolute value in
EVERY topological local frame. This is the crucial unitary
fibre normalization input for the later canonical Quillen norm. -/
theorem originalSpinAssociatedLocalFrameHomeomorph_norm
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (p : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinCoverFrameBase c a b hb y} × ℂ) :
    originalSpinAssociatedFibreNorm c a b hb
      ((originalSpinAssociatedLocalFrameHomeomorph c a b hb y p).val) =
        ‖p.2‖ :=
  originalSpinAssociatedLocalFrame_norm c a b hb y p.1 p.2

end ArithCoh.Jorgenson.ForwardFlatTorus
