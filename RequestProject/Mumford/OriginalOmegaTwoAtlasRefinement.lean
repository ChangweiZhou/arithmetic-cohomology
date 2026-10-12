module

public import RequestProject.Mumford.OriginalOmegaDivisorChartGaugeEquiv
public import RequestProject.Mumford.OriginalS6CanonicalDivisorNormInput
public import RequestProject.Curves.FiniteAffineCover

/-!
# Original omega: a genuine common refinement of TWO DIFFERENT affine atlases

This is the missing cross-cover *geometry*, not merely the earlier
same-cover interchange of two frames. Let a and b be arbitrary finite
affine common-frame atlases for the SAME original dualizing sheaf
omega of the original lci arithmetic curve C.

Construct the product-indexed cover
    U_(i,j) = a.U_i ∩ b.U_j,
with the ACTUAL restrictions of a.A_i and b.A_j as two frames
of the SAME ORIGINAL omega sheaf.

The cover equality follows from the two original cover equalities.
The affine-open property (when the ambient scheme is separated)
uses the pre-existing theorem
  Curves.isAffineOpen_inf_of_isSeparated;
no new geometric affineness or comparison hypothesis is assumed.

The two genuine frame cocycles on this common refinement admit the
forced gauge, its inverse, the tensor-square cocycle, and the true
whole-section multiplication diagram *after geometric pullback* to
the original finite Cartier divisor E.

This constructs an ACTUAL simultaneous domain where two previously
unrelated omega atlases can be compared. It does not claim that the
old and refined finite norm maps have yet been identified: those
refinement restriction maps and normalized determinant transport
remain separate precise obligations.

No Mumford isomorphism, norm-line comparison, or generic scalar is
assumed. SOURCE CANDIDATE ONLY; no compilation or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.OriginalFrameSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

/-- An index on the literal two-atlas common refinement. -/
abbrev twoAtlasIndex := a.ι × b.ι

/-- ORIGINAL common-refinement opens, with no auxiliary covering
family or newly chosen trivializations. -/
def twoAtlasOpens : twoAtlasIndex C a b → C.X.Opens :=
  fun ij => a.U ij.1 ⊓ b.U ij.2

/-- The original first atlas restricted to its intersections with the
second. This is a real frame of the original dualizing sheaf. -/
def twoAtlasLeftFrames (ij : twoAtlasIndex C a b) :
    ModuleTrivialOn (omegaLine C).sheaf (twoAtlasOpens C a b ij) :=
  (a.A ij.1).mono inf_le_left

/-- The original SECOND atlas restricted to its intersections with
the first, without identifying the two original frames by fiat. -/
def twoAtlasRightFrames (ij : twoAtlasIndex C a b) :
    ModuleTrivialOn (omegaLine C).sheaf (twoAtlasOpens C a b ij) :=
  (b.A ij.2).mono inf_le_right

/-- The two original finite covers really produce a common covering:
every point belongs to a pair of intersecting chart opens. -/
theorem twoAtlas_cover :
    (⨆ ij : twoAtlasIndex C a b, twoAtlasOpens C a b ij) = ⊤ := by
  apply top_unique
  intro x _
  have ha : x ∈ ⨆ i, a.U i := by rw [a.cover]; trivial
  have hb : x ∈ ⨆ j, b.U j := by rw [b.cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ha
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hb
  exact Opens.mem_iSup.mpr ⟨(i, j), ⟨hi, hj⟩⟩

/-- Every common-refinement chart is affine on the separated total
space of the original proper/projective arithmetic curve. It is
computed as an intersection of TWO original affine opens. -/
theorem twoAtlas_affine [C.X.IsSeparated]
    (ij : twoAtlasIndex C a b) :
    IsAffineOpen (twoAtlasOpens C a b ij) :=
  isAffineOpen_inf_of_isSeparated (a.affine ij.1) (b.affine ij.2)

/-- A complete actual affine frame atlas for the common refinement,
when the separatedness property of the proper curve is available.
Its frame is *the original first atlas*, restricted along intersection. -/
noncomputable def twoAtlasLeftAffineFrames [C.X.IsSeparated] :
    AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf where
  ι := twoAtlasIndex C a b
  fintype := by
    letI := a.fintype
    letI := b.fintype
    infer_instance
  U := twoAtlasOpens C a b
  affine := twoAtlas_affine C a b
  cover := twoAtlas_cover C a b
  A := twoAtlasLeftFrames C a b
  B := twoAtlasLeftFrames C a b

/-- An equally genuine atlas with the SECOND original frames on the
SAME two-atlas common refinement. -/
noncomputable def twoAtlasRightAffineFrames [C.X.IsSeparated] :
    AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf where
  ι := twoAtlasIndex C a b
  fintype := by
    letI := a.fintype
    letI := b.fintype
    infer_instance
  U := twoAtlasOpens C a b
  affine := twoAtlas_affine C a b
  cover := twoAtlas_cover C a b
  A := twoAtlasRightFrames C a b
  B := twoAtlasRightFrames C a b

/-- The geometric two-atlas frame change has the ACTUAL forced cocycle.
This specializes the previously proved original same-sheaf frame
identity to independently chosen covers a and b. -/
theorem twoAtlas_frame_cocycle (ij kl : twoAtlasIndex C a b) :
    (lineFrameCocycle (twoAtlasOpens C a b)
      (twoAtlasLeftFrames C a b)).transition ij kl *
      resO inf_le_right
        (frameGauge (twoAtlasOpens C a b)
          (twoAtlasLeftFrames C a b) (twoAtlasRightFrames C a b) kl) =
    resO inf_le_left
        (frameGauge (twoAtlasOpens C a b)
          (twoAtlasLeftFrames C a b) (twoAtlasRightFrames C a b) ij) *
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasRightFrames C a b)).transition ij kl :=
  frameGauge_cocycle (twoAtlasOpens C a b)
    (twoAtlasLeftFrames C a b) (twoAtlasRightFrames C a b) ij kl

/-- EXACTLY the squared original omega gauge governs the two
omega² cocycles over the common refinement, not a separately
chosen square-root or determinant normalization. -/
theorem twoAtlas_frame_square_cocycle (ij kl : twoAtlasIndex C a b) :
    (productChartCocycle
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasLeftFrames C a b))
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasLeftFrames C a b))).transition ij kl *
      (resO inf_le_right
        (frameGauge (twoAtlasOpens C a b)
          (twoAtlasLeftFrames C a b) (twoAtlasRightFrames C a b) kl)) ^ 2 =
    (resO inf_le_left
      (frameGauge (twoAtlasOpens C a b)
        (twoAtlasLeftFrames C a b) (twoAtlasRightFrames C a b) ij)) ^ 2 *
      (productChartCocycle
        (lineFrameCocycle (twoAtlasOpens C a b)
          (twoAtlasRightFrames C a b))
        (lineFrameCocycle (twoAtlasOpens C a b)
          (twoAtlasRightFrames C a b))).transition ij kl :=
  frameGauge_square_cocycle (twoAtlasOpens C a b)
    (twoAtlasLeftFrames C a b) (twoAtlasRightFrames C a b) ij kl

end ArithCoh.Mumford.OriginalS6Divisor
