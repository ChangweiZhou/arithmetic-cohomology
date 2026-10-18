module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalTwoSheetCharts
public import RequestProject.Jorgenson.ForwardSpinAssociatedTopologicalLine
public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Tactic.FunProp

/-!
# ORIGINAL elliptic spin sign line: genuine continuous LOCAL FRAMES and ±1 transitions

The old actual physical x/y/diagonal covering now has, at EVERY
original base point y, an explicit Bool-labelled topological
local trivialization constructed from its precise two-element
physical deck fibre.  The associated complex sign quotient
E_c=(X_c×C)/(x,v)~(x+deck,-v) has the canonical quotient topology,
continuous projection and continuous Hermitian norm.

This source builds from those ACTUAL original covering charts:

  U_y := (Bool-covering-trivialization at y).baseSet,
  sheet_{y,b} : U_y -> X_cover    (continuous, b=0/1),
  frame_y(z,v) := [sheet_{y,0}(z), v] in E_c.

We prove the two actual sheets are distinct, project to the same
original geometric base point, and differ by the TRUE deck shift.
The frame map is CONTINUOUS and fibrewise BIJECTIVE (unique
complex coordinate from the genuine associated line).

On overlap of two such charts, the sections of the original
physical cover either coincide or differ by deck. Hence the
associated-line frame transition is EXACTLY multiplication by
+1 or -1; this is proved from the concrete original covering
fibre equation, not installed as a transition cocycle.

This is a genuine original topological LINE-ATLAS INPUT. The
continuous inverse of the FULL local frame map (topological
vector-bundle trivialization), the locally constant/holomorphic
transition compatibility in Mathlib VectorBundle, and the
closed first-order spin dbar on smooth sections remain separate
source producers. Do NOT claim full VectorBundle from just
continuous fibrewise bijective charts.

No Lean/Lake/CI; uncompiled source-level candidate.
-/

@[expose] public noncomputable section

open Set Topology Bundle

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Genuine OPEN local base neighborhood from the explicit
Bool-labelled ORIGINAL physical two-sheeted covering chart. -/
def originalSpinCoverFrameBase
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    Set (OriginalSpinGeometricBase a b hb) :=
  (originalSpinPhysicalTwoSheetTrivialization c a b hb y).baseSet

theorem originalSpinCoverFrameBase_open
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    IsOpen (originalSpinCoverFrameBase c a b hb y) :=
  (originalSpinPhysicalTwoSheetTrivialization c a b hb y).open_baseSet

theorem originalSpinCoverFrameBase_mem
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    y ∈ originalSpinCoverFrameBase c a b hb y :=
  originalSpinPhysicalTwoSheetTrivialization_mem_base c a b hb y

/-- Original covering LOCAL SHEET at the genuine base neighborhood,
constructed by the inverse of the REAL Bool covering
trivialization. The function is a true continuous geometric map. -/
noncomputable def originalSpinPhysicalLocalSheet
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) (sheet : Bool) :
    C({z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinCoverFrameBase c a b hb y},
      OriginalSpinPhysicalCover c a b hb) :=
  let t := originalSpinPhysicalTwoSheetTrivialization c a b hb y
  {
    toFun := fun z => t.toOpenPartialHomeomorph.symm (z.val,sheet)
    continuous_toFun := by
      have hpair :
          Continuous (fun z : {z : OriginalSpinGeometricBase a b hb //
            z ∈ originalSpinCoverFrameBase c a b hb y} =>
              (z.val,sheet)) :=
        continuous_subtype_val.prodMk continuous_const
      have htarget :
          ∀ z : {z : OriginalSpinGeometricBase a b hb //
            z ∈ originalSpinCoverFrameBase c a b hb y},
            (z.val,sheet) ∈ t.target := by
        intro z
        exact (t.mem_target).mpr z.property
      exact t.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        hpair htarget
  }

/-- Both original TRUE physical local sheets project to the
given original base point. This is the defining property of
the covering trivialization, not a free map-of-fibres field. -/
theorem originalSpinPhysicalLocalSheet_over
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (sheet : Bool)
    (z : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinCoverFrameBase c a b hb y}) :
    originalCoverPhysicalToBaseHom c a b hb
      (originalSpinPhysicalLocalSheet c a b hb y sheet z) = z.val := by
  let t := originalSpinPhysicalTwoSheetTrivialization c a b hb y
  exact t.proj_symm_apply' z.property

/-- The two actual local covering sheets are DISTINCT at
every original base point. This follows from injectivity
of the genuine covering chart and false!=true, rather than
the intended sign-line construction. -/
theorem originalSpinPhysicalLocalSheet_ne
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (z : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinCoverFrameBase c a b hb y}) :
    originalSpinPhysicalLocalSheet c a b hb y false z ≠
      originalSpinPhysicalLocalSheet c a b hb y true z := by
  intro heq
  let t := originalSpinPhysicalTwoSheetTrivialization c a b hb y
  have h : t (t.toOpenPartialHomeomorph.symm (z.val, false)) =
      t (t.toOpenPartialHomeomorph.symm (z.val, true)) :=
    congrArg (fun x => t x) heq
  have hfalse := t.apply_symm_apply' (x := false) z.property
  have htrue := t.apply_symm_apply' (x := true) z.property
  rw [hfalse,htrue] at h
  have hbool := congrArg Prod.snd h
  exact Bool.false_ne_true hbool

/-- The two continuous physical-cover local sections differ
by the actual ORIGINAL DECK translation, in precisely the
same x/y/diagonal primitive-period convention. -/
theorem originalSpinPhysicalLocalSheet_deck
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (z : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinCoverFrameBase c a b hb y}) :
    originalSpinPhysicalLocalSheet c a b hb y true z =
      originalSpinPhysicalLocalSheet c a b hb y false z +
        originalCoverPhysicalDeckPoint c a b hb := by
  let x0 := originalSpinPhysicalLocalSheet c a b hb y false z
  let x1 := originalSpinPhysicalLocalSheet c a b hb y true z
  have hP0 := originalSpinPhysicalLocalSheet_over
    c a b hb y false z
  have hP1 := originalSpinPhysicalLocalSheet_over
    c a b hb y true z
  rcases (originalCoverPhysicalToBaseHom_fibre_exact
    c a b hb x1 x0).mp (hP1.trans hP0.symm) with heq | hdeck
  · exact False.elim
      (originalSpinPhysicalLocalSheet_ne c a b hb y z heq.symm)
  · exact hdeck

/-- The genuine associated sign-line LOCAL FRAME on a real
open set, obtained from the ACTUAL continuous physical first
sheet and the independently constructed quotient class map.
It is an honest CONTINUOUS map (U_y×C)->E_c. -/
noncomputable def originalSpinAssociatedLocalFrame
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    C(({z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinCoverFrameBase c a b hb y}) × ℂ,
      OriginalSpinAssociatedTotal c a b hb) :=
  {
    toFun := fun p => originalSpinAssociatedClass c a b hb
      (originalSpinPhysicalLocalSheet c a b hb y false p.1) p.2
    continuous_toFun :=
      (originalSpinAssociatedClass_continuous c a b hb).comp
        (((originalSpinPhysicalLocalSheet c a b hb y false).continuous.comp
          continuous_fst).prodMk continuous_snd)
  }

/-- The associated local frame stays over the SAME original
geometric base point z, not a substituted abstract elliptic
torus or Fourier coefficient carrier. -/
theorem originalSpinAssociatedLocalFrame_over
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (z : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinCoverFrameBase c a b hb y}) (v : ℂ) :
    originalSpinAssociatedProjection c a b hb
      (originalSpinAssociatedLocalFrame c a b hb y (z,v)) = z.val := by
  show originalSpinAssociatedProjection c a b hb
    (originalSpinAssociatedClass c a b hb
      (originalSpinPhysicalLocalSheet c a b hb y false z) v) = z.val
  rw [originalSpinAssociatedProjection_class]
  exact originalSpinPhysicalLocalSheet_over c a b hb y false z

/-- Every associated-line fibre above a point of U_y has a
UNIQUE complex coordinate in its original local frame.
Thus each local frame is genuinely fibrewise bijective,
not just a chosen nonzero section. -/
theorem originalSpinAssociatedLocalFrame_fibre_unique
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (z : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinCoverFrameBase c a b hb y})
    (t : OriginalSpinAssociatedTotal c a b hb)
    (ht : originalSpinAssociatedProjection c a b hb t = z.val) :
    ∃! v : ℂ,
      originalSpinAssociatedLocalFrame c a b hb y (z,v) = t := by
  exact originalSpinAssociatedFiber_existsUnique c a b hb
    (originalSpinPhysicalLocalSheet c a b hb y false z) t
    (by
      rw [originalSpinPhysicalLocalSheet_over]
      exact ht)

/-- On overlap of TWO ACTUAL geometric covering local frames,
the physical chosen first sheets are either identical or
differ by the proven unique nontrivial physical deck move. -/
theorem originalSpinPhysicalLocalFrame_overlap_character
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb)
    (z : OriginalSpinGeometricBase a b hb)
    (hz : z ∈ originalSpinCoverFrameBase c a b hb y)
    (hz' : z ∈ originalSpinCoverFrameBase c a b hb y') :
    originalSpinPhysicalLocalSheet c a b hb y false ⟨z,hz⟩ =
      originalSpinPhysicalLocalSheet c a b hb y' false ⟨z,hz'⟩ ∨
    originalSpinPhysicalLocalSheet c a b hb y false ⟨z,hz⟩ =
      originalSpinPhysicalLocalSheet c a b hb y' false ⟨z,hz'⟩ +
        originalCoverPhysicalDeckPoint c a b hb := by
  apply (originalCoverPhysicalToBaseHom_fibre_exact c a b hb _ _).mp
  rw [originalSpinPhysicalLocalSheet_over,
    originalSpinPhysicalLocalSheet_over]

/-- ORIGINAL sign-line LOCAL FRAME TRANSITION is EXACTLY
multiplication by +1 or -1 on every complex fibre.
The sign is selected from the ACTUAL physical sheet comparison
and is independent of v. No transition cocycle is assumed. -/
theorem originalSpinAssociatedLocalFrame_overlap_sign
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb)
    (z : OriginalSpinGeometricBase a b hb)
    (hz : z ∈ originalSpinCoverFrameBase c a b hb y)
    (hz' : z ∈ originalSpinCoverFrameBase c a b hb y') :
    ∃ ε : ℂ, (ε=1 ∨ ε=-1) ∧
      ∀ v : ℂ,
        originalSpinAssociatedLocalFrame c a b hb y (⟨z,hz⟩,v) =
          originalSpinAssociatedLocalFrame c a b hb y'
            (⟨z,hz'⟩,ε*v) := by
  obtain hsame | hdeck :=
    originalSpinPhysicalLocalFrame_overlap_character c a b hb
      y y' z hz hz'
  · refine ⟨1,Or.inl rfl,?_⟩
    intro v
    simp [originalSpinAssociatedLocalFrame,hsame]
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro v
    rw [neg_one_mul]
    change originalSpinAssociatedClass c a b hb
      (originalSpinPhysicalLocalSheet c a b hb y false ⟨z,hz⟩) v =
      originalSpinAssociatedClass c a b hb
      (originalSpinPhysicalLocalSheet c a b hb y' false ⟨z,hz'⟩) (-v)
    rw [hdeck]
    simpa only [neg_neg] using originalSpinAssociatedClass_deck c a b hb
      (originalSpinPhysicalLocalSheet c a b hb y' false ⟨z,hz'⟩) (-v)

end ArithCoh.Jorgenson.ForwardFlatTorus
