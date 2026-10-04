module

public import RequestProject.SerreLambda.S3BDualSourceCoordinates
public import RequestProject.SerreLambda.SerreTargetFrames
public import RequestProject.ClosedImmersion.ProjectivePushforward

/-! Reconstruct actual geometric Serre-target sections from the prescribed
signed Ext coordinate of an actual S3B cycle. The target and its frames were
fixed independently of the resolution. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre ArithCoh.Geom ArithCoh.Curves
namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

local instance : IsClosedImmersion C.embedding := C.closed

include hL in
theorem s3bArithmeticSource_isFinitePresentation :
    ((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation :=
  ArithCoh.ClosedImmersion.arithmeticCurve_pushforward_isFinitePresentation_of_localFrames
    C.toProjectiveFlatRelativeCurve L (fun x =>
      ⟨lineInverseCover L hL x, (hL x).choose_spec.1,
        ⟨lineInverseOriginalCoordinates L hL x⟩⟩)

/-- Simultaneous original equation, omega, and L frames on an ambient affine open. -/
structure SerreAffineFrameData (V : (space (𝓞 K) C.dimension).Opens) where
  index : serreTargetIndex C
  affine : IsAffineOpen V
  equations : V ≤ C.regularImmersion.U index.1
  omega : V ≤ stdOpen (𝓞 K) C.dimension index.2.1
  line : C.embedding ⁻¹ᵁ V ≤ lineInverseCover L hL index.2.2

namespace SerreAffineFrameData

variable {C L hL} {V : (space (𝓞 K) C.dimension).Opens}
    (d : SerreAffineFrameData C L hL V)

/-- The source inverse image lies in the actual target-frame cover. -/
theorem preimage_le : C.embedding ⁻¹ᵁ V ≤ serreTargetCover C L hL d.index :=
  fun _ hx => ⟨⟨d.equations hx, d.omega hx⟩, d.line hx⟩

/-- Restrict the same original frame data, retaining every actual map. -/
def restrict {W : (space (𝓞 K) C.dimension).Opens} (h : W ≤ V)
    (hW : IsAffineOpen W) : SerreAffineFrameData C L hL W where
  index := d.index
  affine := hW
  equations := h.trans d.equations
  omega := h.trans d.omega
  line := (C.embedding.preimage_mono h).trans d.line

end SerreAffineFrameData

variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]

/-- The actual local cycle map into the independently defined pushforward target. -/
def s3bSerreLocalMap {V : (space (𝓞 K) C.dimension).Opens}
    (d : SerreAffineFrameData C L hL V) :
    Γ(s3bDualCycleSheaf (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L)
      C.codimension, V) →ₗ[Γ(space (𝓞 K) C.dimension, V)]
        Γ((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL), V) where
  toFun z := ((serreTargetCoordinates C L hL d.index).e
    (C.embedding ⁻¹ᵁ V) d.preimage_le).symm
      (s3bDualCycleSourceCoordinate C.embedding L C.regularImmersion d.index.1
        (lineInverseOriginalFrame L hL d.index.2.2) d.affine d.equations d.line
        d.index.2.1 d.omega z)
  map_add' x y := by rw [map_add, map_add]
  map_smul' r z := by
    change ((serreTargetCoordinates C L hL d.index).e
      (C.embedding ⁻¹ᵁ V) d.preimage_le).symm
        (s3bDualCycleSourceCoordinate C.embedding L C.regularImmersion d.index.1
          (lineInverseOriginalFrame L hL d.index.2.2) d.affine d.equations d.line
          d.index.2.1 d.omega (r • z)) =
      C.embedding.app V r • _
    rw [s3bDualCycleSourceCoordinate_smul, ← smul_eq_mul, map_smul]

/-- The map has exactly the signed original Ext coordinate. -/
theorem s3bSerreLocalMap_coordinate {V : (space (𝓞 K) C.dimension).Opens}
    (d : SerreAffineFrameData C L hL V)
    (z : Γ(s3bDualCycleSheaf (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension, V)) :
    (serreTargetCoordinates C L hL d.index).e (C.embedding ⁻¹ᵁ V) d.preimage_le
      (s3bSerreLocalMap C L hL d z) =
    s3bDualCycleSourceCoordinate C.embedding L C.regularImmersion d.index.1
      (lineInverseOriginalFrame L hL d.index.2.2) d.affine d.equations d.line
      d.index.2.1 d.omega z :=
  LinearEquiv.apply_symm_apply _ _

/-- Reconstructing the target section commutes with literal section restriction. -/
theorem s3bSerreLocalMap_restrict {V W : (space (𝓞 K) C.dimension).Opens}
    (d : SerreAffineFrameData C L hL V) (h : W ≤ V) (hW : IsAffineOpen W)
    (z : Γ(s3bDualCycleSheaf (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension, V)) :
    ((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL)).presheaf.map
        (homOfLE h).op (s3bSerreLocalMap C L hL d z) =
      s3bSerreLocalMap C L hL (d.restrict h hW)
        ((s3bDualCycleSheaf (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L)
          C.codimension).presheaf.map (homOfLE h).op z) := by
  have hr := ModuleTrivialOn.symm_res (serreTargetCoordinates C L hL d.index)
    (C.embedding ⁻¹ᵁ V) (C.embedding ⁻¹ᵁ W) d.preimage_le
    (C.embedding.preimage_mono h)
    (s3bDualCycleSourceCoordinate C.embedding L C.regularImmersion d.index.1
      (lineInverseOriginalFrame L hL d.index.2.2) d.affine d.equations d.line
      d.index.2.1 d.omega z)
  have hc := s3bDualCycleSourceCoordinate_restriction C.embedding L C.regularImmersion
    d.index.1 (lineInverseOriginalFrame L hL d.index.2.2) d.affine hW
    d.equations d.line h d.index.2.1 d.omega z
  exact hr.trans (congrArg
    (((serreTargetCoordinates C L hL d.index).e (C.embedding ⁻¹ᵁ W)
      ((C.embedding.preimage_mono h).trans d.preimage_le)).symm) hc.symm)

end ArithCoh.SerreLambda
