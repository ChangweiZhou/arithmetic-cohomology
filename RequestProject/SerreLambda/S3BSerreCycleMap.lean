module

public import RequestProject.SerreLambda.ModuleSheafBasisMap
public import RequestProject.SerreLambda.S3BSerreLocalBasis
public import RequestProject.SerreLambda.S3BSerreLocalCompatibility

/-! The actual map from the top cycle sheaf to the independently constructed
geometric Serre target, obtained from its prescribed affine Ext coordinates. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre ArithCoh.Geom
namespace ArithCoh.SerreLambda

/-- The actual pushforward has only the zero section off the source image. -/
theorem serrePushforwardSection_subsingleton {X Y : Scheme.{0}} (i : X ⟶ Y)
    (G : X.Modules) {V : Y.Opens} (hV : i ⁻¹ᵁ V = ⊥) :
    Subsingleton Γ((Scheme.Modules.pushforward i).obj G, V) :=
  AddCommGrpCat.isZero_iff_subsingleton.mp
    ((TopCat.Sheaf.isTerminalOfEqEmpty ⟨G.presheaf, G.isSheaf⟩ hV).isZero)

variable {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

local instance : IsClosedImmersion C.embedding := C.closed

section Presented
variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]

/-- Actual section maps on the adapted ambient basis. -/
def s3bSerreBasisApp (V : (space (𝓞 K) C.dimension).Opens)
    (_hV : s3bSerreAdmissibleAffine C L hL V) :
    Γ(s3bDualCycleSheaf (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L)
      C.codimension, V) →ₗ[Γ(space (𝓞 K) C.dimension, V)]
        Γ((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL), V) := by
  classical
  exact if hd : Nonempty (SerreAffineFrameData C L hL V) then
    s3bSerreLocalMap C L hL hd.some else 0

/-- Every original simultaneous frame gives the same prescribed component. -/
theorem s3bSerreBasisApp_eq_local {V : (space (𝓞 K) C.dimension).Opens}
    (hV : s3bSerreAdmissibleAffine C L hL V) (d : SerreAffineFrameData C L hL V)
    (z : Γ(s3bDualCycleSheaf (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension, V)) :
    s3bSerreBasisApp C L hL V hV z = s3bSerreLocalMap C L hL d z := by
  classical
  unfold s3bSerreBasisApp
  split_ifs with hd
  · exact s3bSerreLocalMap_independent C L hL hd.some d z
  · exact False.elim (hd ⟨d⟩)

/-- The components are natural under every actual inclusion of adapted basis opens. -/
theorem s3bSerreBasisApp_restrict {V W : (space (𝓞 K) C.dimension).Opens}
    (hV : s3bSerreAdmissibleAffine C L hL V)
    (hW : s3bSerreAdmissibleAffine C L hL W) (h : W ≤ V)
    (z : Γ(s3bDualCycleSheaf (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension, V)) :
    ((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL)).presheaf.map
        (homOfLE h).op (s3bSerreBasisApp C L hL V hV z) =
      s3bSerreBasisApp C L hL W hW
        ((s3bDualCycleSheaf (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L)
          C.codimension).presheaf.map (homOfLE h).op z) := by
  classical
  by_cases hd : Nonempty (SerreAffineFrameData C L hL V)
  · let d := hd.some
    rw [s3bSerreBasisApp_eq_local C L hL hV d,
      s3bSerreBasisApp_eq_local C L hL hW (d.restrict h hW.1)]
    exact s3bSerreLocalMap_restrict C L hL d h hW.1 z
  · have hemptyV : C.embedding ⁻¹ᵁ V = ⊥ := hV.2.2.resolve_right hd
    have hemptyW : C.embedding ⁻¹ᵁ W = ⊥ := by
      apply bot_unique
      simpa only [hemptyV] using C.embedding.preimage_mono h
    haveI := serrePushforwardSection_subsingleton C.embedding
      (arithmeticSerreTarget C L hL) hemptyW
    exact Subsingleton.elim _ _

/-- Index the proved basis by its actual ambient opens. -/
abbrev s3bSerreBasisIndex :=
  {V : (space (𝓞 K) C.dimension).Opens // s3bSerreAdmissibleAffine C L hL V}

theorem s3bSerreBasisIndex_isBasis :
    Opens.IsBasis (Set.range (fun V : s3bSerreBasisIndex C L hL => V.1)) := by
  simpa only [Subtype.range_val_subtype] using s3bSerreAdmissibleAffine_isBasis C L hL

/-- The prescribed natural linear maps on the proved ambient basis. -/
def s3bSerreBasisMap :
    ModuleBasisMap (fun V : s3bSerreBasisIndex C L hL => V.1)
      (P := s3bDualCycleSheaf (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
      (Q := (Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL)) where
  app V := s3bSerreBasisApp C L hL V.1 V.2
  res V W h z := s3bSerreBasisApp_restrict C L hL V.2 W.2 h z

/-- The genuine O-linear sheaf map to the independent geometric Serre target. -/
def s3bSerreCycleMap :
    s3bDualCycleSheaf (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L)
      C.codimension ⟶
      (Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL) :=
  (s3bSerreBasisMap C L hL).hom (s3bSerreBasisIndex_isBasis C L hL)

/-- Literal components of the global map are the prescribed local cycle maps. -/
theorem s3bSerreCycleMap_app {V : (space (𝓞 K) C.dimension).Opens}
    (d : SerreAffineFrameData C L hL V)
    (z : Γ(s3bDualCycleSheaf (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension, V)) :
    (s3bSerreCycleMap C L hL).app V z = s3bSerreLocalMap C L hL d z := by
  have hV : s3bSerreAdmissibleAffine C L hL V :=
    ⟨d.affine, ⟨d.index.2.1, d.omega⟩, Or.inr ⟨d⟩⟩
  have hc := (s3bSerreBasisMap C L hL).hom_app
    (s3bSerreBasisIndex_isBasis C L hL) ⟨V, hV⟩ z
  exact hc.trans (s3bSerreBasisApp_eq_local C L hL hV d z)

/-- The global map retains the exact original signed affine Ext coordinate. -/
theorem s3bSerreCycleMap_coordinate {V : (space (𝓞 K) C.dimension).Opens}
    (d : SerreAffineFrameData C L hL V)
    (z : Γ(s3bDualCycleSheaf (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension, V)) :
    (serreTargetCoordinates C L hL d.index).e (C.embedding ⁻¹ᵁ V) d.preimage_le
      ((s3bSerreCycleMap C L hL).app V z) =
    s3bDualCycleSourceCoordinate C.embedding L C.regularImmersion d.index.1
      (lineInverseOriginalFrame L hL d.index.2.2) d.affine d.equations d.line
      d.index.2.1 d.omega z :=
  (congrArg ((serreTargetCoordinates C L hL d.index).e
    (C.embedding ⁻¹ᵁ V) d.preimage_le) (s3bSerreCycleMap_app C L hL d z)).trans
      (s3bSerreLocalMap_coordinate C L hL d z)

end Presented

/-- The arithmetic endpoint derives finite presentation from the given line
frames; the map retains the literal original cycle sheaf and geometric target. -/
def arithmeticS3BSerreCycleMap :
    letI := s3bArithmeticSource_isFinitePresentation C L hL
    s3bDualCycleSheaf (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L)
      C.codimension ⟶
      (Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreCycleMap C L hL

/-- Original affine coordinate formula for the arithmetic map, with finite
presentation discharged from the supplied geometric line frames. -/
theorem arithmeticS3BSerreCycleMap_coordinate
    {V : (space (𝓞 K) C.dimension).Opens} (d : SerreAffineFrameData C L hL V) :
    letI := s3bArithmeticSource_isFinitePresentation C L hL
    ∀ z : Γ(s3bDualCycleSheaf (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension, V),
    (serreTargetCoordinates C L hL d.index).e (C.embedding ⁻¹ᵁ V) d.preimage_le
      ((arithmeticS3BSerreCycleMap C L hL).app V z) =
    s3bDualCycleSourceCoordinate C.embedding L C.regularImmersion d.index.1
      (lineInverseOriginalFrame L hL d.index.2.2) d.affine d.equations d.line
      d.index.2.1 d.omega z := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  intro z
  exact s3bSerreCycleMap_coordinate C L hL d z

end ArithCoh.SerreLambda
